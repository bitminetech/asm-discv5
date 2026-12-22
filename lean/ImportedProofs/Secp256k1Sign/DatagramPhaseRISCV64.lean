import ImportedProofs.Secp256k1Sign.DatagramPairedRISCV64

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

def SafeOperands (s : CPU) (b : Segment) :=
  ∀ a ∈ b.operands s, a.permitted s.mem = true

def Runtime.width (r : Runtime layout ordinary) (part : Segment) :=
  (block r.link part.part).length

def Runtime.phase (r : Runtime layout ordinary) (tick : Nat) (m : RegisterMachine)
    (s : CPU) (part : Segment) (edge : Edge) (n : RegisterMachine) :=
  ∃ o, r.localRun tick m s part o ∧ r.callRun (tick + r.width part) o edge n

theorem Running.advance (h : Running r m s) (tick : Nat) (part : Segment) (edge : Edge)
    (pc : s.pc = r.initial.pc + BitVec.ofNat 64 (offset part.part))
    (args : SafeOperands s part)
    (ip : (applyArgs part.ops s).pc = r.initial.pc + BitVec.ofNat 64 (site edge)) :
    ∃ n, r.phase tick m s part edge n ∧
      Running r n (entryState r.link edge r.initial.pc (applyArgs part.ops s)) := by
  obtain ⟨o,steps,mid⟩ := h.block tick part pc args
  obtain ⟨n,call,done⟩ := mid.call (tick + r.width part) edge ip
  exact ⟨n,⟨o,steps,call⟩,done⟩

structure Admitted (r : Runtime layout ordinary) : Prop where
  mapped : VirtualState layout r.entered r.initial
  text : Installed r.link r.initial.pc r.initial
  allowed : SafeOperands r.initial .entry

theorem Admitted.enter (h : Admitted r) :
    ∃ m, r.phase 0 r.entered r.initial .entry .copyEndpoint m ∧
      Running r m (toEndpoint r.link r.initial) := by
  have first : Running r r.entered r.initial :=
    ⟨h.text,h.mapped,fun _ _ => rfl,fun _ => rfl,fun _ _ h => h,.refl _ _,.refl _,rfl,rfl⟩
  exact first.advance 0 .entry .copyEndpoint (by change _ = _ + 0#64; simp)
    h.allowed (open_frame r.initial).pc

def TextApart (r : Runtime layout ordinary) (c : CopySite) :=
  ∀ q, (r.initial.mem.perm q).x = true → ∀ j < c.bytes,
    layout.backing q ≠ layout.backing (c.dst + BitVec.ofNat 64 j)

theorem Running.copy {c : CopySite} (h : Running r m s) (a : MoveEntry c p m)
    (run : Call c.pc m n xs) (w : MoveMapping layout p c)
    (ram : p.ordinary = ordinary) (code : TextApart r c) :
    Running r n (projection layout n s) ∧ (projection layout n s).pc = c.back := by
  have mapped := copy_projection a.ready run h.mapped
  rw [ram] at mapped
  obtain ⟨data,pc,_⟩ := a.project run h.mapped w
  refine ⟨h.resume mapped ?_,pc⟩
  intro q exec
  rw [← h.permission] at exec
  exact data.frame q (code q exec)

end Discv5.OnDatagram.RISCV64
