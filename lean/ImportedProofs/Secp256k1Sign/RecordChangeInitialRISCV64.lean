import ImportedProofs.Secp256k1Sign.RecordChangeNativeRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeFetchRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRoundRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission copy_preserved_cell)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 38000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {c : Copy.RISCV64.Placement} {m n k : RegisterMachine} {s t : CPU}
    {x : Input} {req : Request} {sk : Vector UInt8 32} {live : Addr → Prop}

def SafeOperands (s : CPU) (b : Segment) :=
  ∀ a ∈ b.operands s, a.permitted s.mem = true

structure Admitted (r : Runtime layout ordinary) : Prop where
  mapped : VirtualState layout r.entered r.initial
  text : Installed r.initial.pc r.initial
  allowed : SafeOperands r.initial .enter

def Entered (r : Runtime layout ordinary) (m : RegisterMachine) :=
  Running r m (saveCall r.initial) ∧
    ∃ u, r.localRun 0 r.entered r.initial .enter u ∧ r.callRun Segment.enter.code.length u .save m

theorem Admitted.enter (h : Admitted r) : ∃ m, Entered r m := by
  have first : Running r r.entered r.initial :=
    ⟨h.text.code,h.mapped,fun _ _ => rfl,fun _ => rfl,fun _ _ h => h,.refl _ _,.refl _,rfl,rfl⟩
  obtain ⟨u,steps,atSave⟩ := first.block 0 .enter (by change _ = _ + 0#64; simp) h.allowed
  obtain ⟨out,call,loaded⟩ := atSave.call Segment.enter.code.length .save (open_frame r.initial).pc
  exact ⟨out,loaded,u,steps,call⟩

theorem Entered.resume {snapshot}
    (first : Entered r m)
    (grant : SaveGrant layout c r.initial m)
    (save : Saved c r.initial m n snapshot) (ram : c.ordinary = ordinary)
    (code : ∀ q, (r.initial.mem.perm q).x = true → ∀ j < 1544,
      layout.backing q ≠ c.physical (tmpPtr r.initial + BitVec.ofNat 64 j)) :
    Running r n (projection layout n (saveCall r.initial)) := by
  have site := at_save grant
  have entry := site.entry grant
  have run := save.1.1
  have mapped := copy_projection entry run first.1.mapped
  rw [ram] at mapped
  apply first.1.resume mapped
  intro q exec
  refine copy_preserved_cell entry run first.1.mapped q ?_
  rintro ⟨i,hi,overlap⟩
  have length : (Copy.RISCV64.output m).size = 1544 := by
    rw [Copy.RISCV64.output,Copy.RISCV64.count,site.length]
    rfl
  have dst : Copy.RISCV64.pointer m = tmpPtr r.initial := by
    rw [Copy.RISCV64.pointer,site.dst]
    rfl
  rw [← first.1.permission] at exec
  rw [length] at hi
  rw [dst] at overlap
  exact code q exec i hi (BitVec.eq_of_toNat_eq overlap)

theorem mapped_frame (first : VirtualState layout m s) (second : VirtualState layout n t)
    (bytes : t.mem = s.mem) (physical : ∀ q, p.physical q = layout.backing q)
    (visible : ∀ q, live q → layout.observed q) :
    Retained live (view p m).byteAt (view p n).byteAt := by
  intro q hq
  change (n.mem[(p.physical q).toNat]?).getD 0 = (m.mem[(p.physical q).toNat]?).getD 0
  rw [physical,second.ram q (visible q hq),first.ram q (visible q hq),bytes]

end Discv5.RecordChange.RISCV64
