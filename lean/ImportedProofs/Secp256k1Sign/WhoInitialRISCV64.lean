import ImportedProofs.Secp256k1Sign.WhoNativeRISCV64
import ImportedProofs.Secp256k1Sign.WhoScopeRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}

def SafeOperands (s : CPU) (b : Segment) :=
  ∀ a ∈ b.operands s, a.permitted s.mem = true

structure Admitted (r : Runtime layout ordinary) : Prop where
  mapped : VirtualState layout r.entered r.initial
  text : Installed r.link r.initial.pc r.initial
  allowed : SafeOperands r.initial .findRequest

def Entered (r : Runtime layout ordinary) (m : RegisterMachine) :=
  Running r m (toLookup r.link r.initial) ∧
    ∃ u, r.localRun 0 r.entered r.initial .findRequest u ∧ r.callRun 16 u .findRequest m

theorem Admitted.enter (h : Admitted r) : ∃ m, Entered r m := by
  have first : Running r r.entered r.initial :=
    ⟨h.text,h.mapped,fun _ _ => rfl,fun _ => rfl,fun _ _ h => h,.refl _ _,.refl _,rfl,rfl⟩
  obtain ⟨u,steps,atLookup⟩ := first.block 0 .findRequest (by change _ = _ + 0#64; simp) h.allowed
  obtain ⟨out,call,loaded⟩ := atLookup.call 16 .findRequest (open_frame r.initial).pc
  exact ⟨out,loaded,u,steps,call⟩

structure SearchGrant (r : Runtime layout ordinary) (p : Placement)
    (i : Input) (m : RegisterMachine) : Prop where
  opening : Opening layout p r.link r.initial m i
  ram : p.ordinary = ordinary
  text : ∀ q, (r.initial.mem.perm q).x = true →
    layout.observed q ∧ ¬RequestFind.RISCV64.OwnedPhysical p m (layout.backing q)

noncomputable def returned (r : Runtime layout ordinary) (n : RegisterMachine) :=
  projection layout n (toLookup r.link r.initial)

theorem Entered.resume (first : Entered r m) (g : SearchGrant r p i m)
    (a : Arrived layout p r.link r.initial m i n xs) :
    Running r n (returned r n) ∧ (returned r n).pc = r.initial.pc + 38 ∧
      (returned r n).reg 10 = pointer i := by
  have mapped := a.projected
  obtain ⟨pc,rc⟩ := a.run.returned r.initial.pc
  have result : n.regs.get? .x10 = some ((returned r n).reg 10) := by
    have reg := mapped.mapped.regs.gprs 10
    change (n.regs.get? .x10).map id = _ at reg
    rwa [Option.map_id] at reg
  refine ⟨?_,Option.some.inj (mapped.mapped.regs.pc.symm.trans pc),
    Option.some.inj (result.symm.trans rc)⟩
  rw [g.ram] at mapped
  apply first.1.resume mapped
  intro q exec
  rw [← first.1.permission] at exec
  obtain ⟨seen,free⟩ := g.text q exec
  rw [← mapped.mapped.ram q seen,← first.1.mapped.ram q seen,a.run.safe.2 _ free]

end Discv5.OnWhoareyou.RISCV64
