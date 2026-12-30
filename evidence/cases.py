import sqlalchemy as sa, queryspy
from sqlalchemy.orm import DeclarativeBase, Mapped, mapped_column, Session
from queryspy import record
class B(DeclarativeBase): pass
class Message(B):
    __tablename__="message"
    id: Mapped[int]=mapped_column(primary_key=True)
    body: Mapped[str]=mapped_column(default="")
class Line(B):
    __tablename__="line"
    order_id: Mapped[int]=mapped_column(primary_key=True)
    no: Mapped[int]=mapped_column(primary_key=True)
class R:
    def __init__(s,k): s.last_read=k
e=sa.create_engine("sqlite://"); B.metadata.create_all(e)
s=Session(e)
s.add_all(Message(id=i) for i in range(2,2001,2)); s.add_all(Line(order_id=o,no=n) for o in range(1,6) for n in range(1,11)); s.commit()
q=lambda k,n=10: sa.select(Message.id).where(Message.id>k).order_by(Message.id).limit(n)
def after(k): return s.scalars(q(k)).all()
def helper(rs):
    for r in rs: after(r.last_read)
def inline(rs):
    for r in rs: s.scalars(sa.select(Message.id).where(Message.id>r.last_read).order_by(Message.id).limit(10)).all()
def lines():
    o,n=0,0
    while rows:=s.execute(sa.select(Line.order_id,Line.no).where(sa.tuple_(Line.order_id,Line.no)>sa.tuple_(sa.literal(o),sa.literal(n))).order_by(Line.order_id,Line.no).limit(10)).all(): o,n=rows[-1]
def lines_or():
    o,n=0,0
    while rows:=s.execute(sa.select(Line.order_id,Line.no).where(sa.or_(Line.order_id>o,sa.and_(Line.order_id==o,Line.no>n))).order_by(Line.order_id,Line.no).limit(10)).all(): o,n=rows[-1]
def lines_first_page_apart():
    c=(Line.order_id,Line.no); rows=s.execute(sa.select(*c).order_by(*c).limit(10)).all()
    while rows:
        o,n=rows[-1]; rows=s.execute(sa.select(*c).where(sa.tuple_(*c)>sa.tuple_(sa.literal(o),sa.literal(n))).order_by(*c).limit(10)).all()
def paging():
    k=0
    while rows:=after(k): k=rows[-1]
def chunks(ids,n):
    for i in range(0,len(ids),n): s.scalars(sa.select(Message.id).where(Message.id.in_(ids[i:i+n]))).all()
def per_customer(lists):
    for l in lists: s.scalars(sa.select(Message.id).where(Message.id.in_(l))).all()
def ranges(bs):
    for a,b in bs: s.scalars(sa.select(Message.id).where(Message.id>=a,Message.id<b)).all()
def settings_loop(n):
    i=0
    while i<n:
        row=s.scalars(sa.select(Message.id).where(Message.id==2)).first()
        if row is None: break
        i+=1
def show(want,name,f,*a):
    with record() as r: f(*a)
    fs=[(x.kind,x.count) for x in r.findings()]
    got="report" if fs else "quiet"
    print(f"{'ok   ' if got==want else 'WRONG'} want={want:6} got={got:6} {len(r.orm_records):3}q  {name}")
rs=lambda *k:[R(x) for x in k]
show("report","N+1 helper, 2 readers 3,5",helper,rs(3,5))
show("report","N+1 helper, 2 readers 5,3",helper,rs(5,3))
show("report","N+1 inline, 2 readers 3,5",inline,rs(3,5))
show("report","N+1 helper, 3 readers 3,5,9",helper,rs(3,5,9))
show("report","N+1 inline, 3 readers 0,20,40",inline,rs(0,20,40))
show("report","N+1 helper, 3 readers 100,50,0",helper,rs(100,50,0))
show("quiet","paging composite key, 10 lines each, tuple",lines)
show("quiet","paging composite key, 10 lines each, OR",lines_or)
ids=list(range(1,301)); show("quiet","chunks of 100, no duplicates",chunks,ids,100)
dup=[i%90+1 for i in range(300)]; show("quiet","chunks of 100, duplicates in list",chunks,dup,100)
show("quiet","chunks of 100, one duplicate",chunks,ids[:299]+[1],100)
show("report","per customer, lists 60 and 20",per_customer,[list(range(60)),list(range(100,120))])
show("report","per customer, lists 7,60,60",per_customer,[list(range(7)),list(range(100,160)),list(range(200,260))])
show("report","per customer, lists 60,55,40",per_customer,[list(range(60)),list(range(100,155)),list(range(200,240))])
show("quiet","key ranges upwards",ranges,[(0,100),(100,200),(200,300)])
show("quiet","key ranges downwards",ranges,[(200,300),(100,200),(0,100)])
show("report","same settings again per item, while with break",settings_loop,4)
show("quiet","paging composite key, first page without WHERE",lines_first_page_apart)
show("quiet","plain paging, ids with gaps",paging)
