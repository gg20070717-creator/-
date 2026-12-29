"""Rebuild the vector illustration for the paper with Python and ReportLab."""
from pathlib import Path
from math import hypot
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

W, H = 438, 129
c = canvas.Canvas(str(Path(__file__).with_name('routes.pdf')), pagesize=(W, H), invariant=1)
c.setTitle('Permitted directed moves and two detours')
c.setAuthor('SixLink project')
ink, edge, face, path = (HexColor(s) for s in ['#162B3A','#687E8B','#EDF3F5','#006765'])
c.setLineCap(1)
c.setLineJoin(1)


def polygon(verts):
    p = c.beginPath()
    p.moveTo(*verts[0])
    for vertex in verts[1:]:
        p.lineTo(*vertex)
    p.close()
    c.setFillColor(face)
    c.drawPath(p, stroke=0, fill=1)


def line(u, v, colour=edge, width=0.95):
    c.setLineWidth(width)
    c.setStrokeColor(colour)
    c.line(*u, *v)


def vertex(p, name=None, dx=0, dy=-13, colour=ink, radius=2.7):
    c.setFillColor(colour)
    c.circle(*p, radius, fill=1, stroke=0)
    if name:
        label(p[0]+dx,p[1]+dy,name)


def label(x,y,s,size=12,colour=ink,font='Times-Italic'):
    c.setFont(font,size)
    c.setFillColor(colour)
    c.drawCentredString(x,y,s)


def arrow(u,v):
    dx,dy=v[0]-u[0],v[1]-u[1]
    length=hypot(dx,dy)
    dx,dy=dx/length,dy/length
    x,y=v[0]-5.3*dx,v[1]-5.3*dy
    line(u,(x,y),path,1.45)
    for t in [-1,1]:
        line((x,y),(x-5.3*dx+2.35*t*dy,y-5.3*dy-2.35*t*dx),path,1.45)


# Directed edges of a polygon. Two offset arrows represent both directions.
s,p,q,v,u,x=(108,17),(36,47),(181,47),(67,87),(150,87),(15,108)
polygon([s,p,v,u,q])
c.setDash(3.0,3.0)
line(s,p)
line(s,q)
c.setDash()
arrow(x,v)
arrow(v,p)
arrow(u,q)
arrow((67,89),(150,89))
arrow((150,85),(67,85))
for pos,name,dx,dy in [(s,'s',0,-13),(p,'p',-10,-3),(q,'q',11,-3),
                       (u,'u',3,8),(v,'v',-2,8),(x,'x',0,8)]:
    vertex(pos,name,dx,dy)
label(108,50,'Q',14,edge)
# Two nonterminal detours sharing the same intermediate vertex z.
s,z,a,b,l,r=(327,17),(327,79),(256,74),(398,74),(243,42),(411,42)
polygon([s,l,a,z,b,r])
for v,w in [(s,l),(l,a),(a,z),(z,b),(b,r),(r,s),(s,z)]:
    line(v,w)
m,n=(285,109),(369,109)
for v,w in [(a,m),(m,z),(z,n),(n,b)]:
    line(v,w,path,1.9)
for v in [l,r]:
    vertex(v,radius=2.25)
for v in [m,n]:
    vertex(v,colour=path,radius=2.35)
for pos,name,dx,dy in [(s,'s',0,-13),(a,'a',-11,0),(b,'b',10,0),(z,'z',0,9)]:
    vertex(pos,name,dx,dy)
label(290,49,'Q',14,edge)
label(364,49,'Q\u2032',14,edge)
c.showPage()
c.save()
