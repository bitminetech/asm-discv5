import ImportedProofs.Secp256k1Sign.DatagramTraceRISCV64
import ImportedProofs.Secp256k1Sign.DatagramFrontRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

open Discv5.RecordBuild.RISCV64 (wrapperObservations)
attribute [local irreducible] applyArgs normalized

def frontEvents (l : LinkLayout) (s t u : CPU) :=
  (wrapperObservations s (block l .entry), fetches l .copyEndpoint s.pc,
   wrapperObservations t (block l .family),
   if familyWord t = 4#64 then wrapperObservations (applyArgs familyTest t) (block l .clear) else [],
   wrapperObservations (normalized t) (block l .packet), fetches l .copyPacket s.pc,
   wrapperObservations u (block l .decode), fetches l .packetDecode s.pc)

variable {u : CPU}

structure FrontFields (b : Buffers) (i : Input) (s t u : CPU) : Prop where
  pc : t.pc = s.pc+48
  family : familyWord t = i.sender.family
  ctx : t.reg 26 = b.scratch
  event : t.reg 9 = b.event
  decode : u.pc = s.pc+112
  scratch : u.reg 26 = b.scratch

theorem CopiedPacket.fields (a : CopiedPacket layout l b i p s t m n o z xs ys)
    (post : u = projection layout z (toPayload l s.pc (normalized t))) :
    FrontFields b i s t u := by
  have h := a.start.prepare a.first a.project a.view a.entry
  have done := h.copied a.start a.first a.project a.second
  dsimp only at done
  rw [← post] at done
  have steps := a.start.first.project a.first a.start.view a.start.endpoint
  dsimp only at steps
  rw [← a.project] at steps
  obtain ⟨_,pc,_,ev,_,ctx⟩ := steps
  obtain ⟨_,_,_,root,event,_⟩ := entry_shape l s
  exact ⟨pc,h.family,ctx.trans (root.trans a.start.scratch),ev.trans (event.trans a.start.event),
    done.2.1,done.2.2.2.1⟩

theorem FrontFields.public {j : Input} {x y w : CPU} (a : FrontFields b i s t u)
    (other : FrontFields b j x y w) (l : LinkLayout) (ip : s.pc = x.pc) (stack : s.reg 2 = x.reg 2)
    (same : i.sender.family = 4#64 ↔ j.sender.family = 4#64) :
    frontEvents l s t u = frontEvents l x y w := by
  have first := Segment.public .entry l ip stack
  have pc : t.pc = y.pc := by rw [a.pc,other.pc,ip]
  have ctx := a.ctx.trans other.ctx.symm
  have test := Segment.public .family l pc ctx
  have eq : familyWord t = 4#64 ↔ familyWord y = 4#64 := by rw [a.family,other.family];exact same
  obtain ⟨atClear,_,_,_,_,_,root⟩ := family_effect t _ a.pc
  obtain ⟨nextClear,_,_,_,_,_,ptr⟩ := family_effect y _ other.pc
  have next : (applyArgs familyTest t).pc = (applyArgs familyTest y).pc := by
    simp only [atClear,nextClear,ip,eq]
  have clearEq := Segment.public .clear l next (root.trans (ctx.trans ptr.symm))
  obtain ⟨atPacket,_,_,src,reg⟩ := normalize_effect t _ a.pc
  obtain ⟨nextPacket,_,_,src',reg'⟩ := normalize_effect y _ other.pc
  have packet := Segment.public .packet l (atPacket.trans ((congrArg (· + 66) ip).trans nextPacket.symm))
    ⟨src.trans (a.event.trans (other.event.symm.trans src'.symm)),reg.trans (ctx.trans reg'.symm)⟩
  have decode := Segment.public .decode l (a.decode.trans ((congrArg (· + 112) ip).trans other.decode.symm))
    (a.scratch.trans other.scratch.symm)
  simp only [Segment.part] at first test clearEq packet decode
  unfold frontEvents
  simp only [first,test,clearEq,packet,decode,ip,eq]

end Discv5.OnDatagram.RISCV64
