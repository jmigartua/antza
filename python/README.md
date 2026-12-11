# antza (Python)

An open symmetry engine for pseudosymmetry and symmetry modes, with its group theory checked by the Lean proof
assistant, called from Python. Every answer is the engine's JSON card, as a dict; nothing is written to disk and
nothing is sent anywhere.

```python
import antza
antza.chain("structure.cif")                 # the chain of minimal supergroups up to the aristotype
antza.pseudo("structure.cif")                # the Bilbao server's PSEUDO, as Antza computes it
print(antza.pseudo(text, as_text=True))      # the same in PSEUDO's own layout
antza.displace_to("structure.cif", 225, "1/2a-1/2b,1/2a+1/2b,c;0,0,0")
```

Licence: the engine MIT OR Apache-2.0; CrysFML's tables in `antza/lgpl/` under the GNU LGPL version 3, read at run time.
