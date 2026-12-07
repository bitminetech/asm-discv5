import Proofs.Discv5ENRTextDecodeRISCV64TraceCore
import Proofs.Discv5ENRTextDecodeRISCV64FirstReturn

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

theorem observe_success {s t : Machine} {pc : Address}
    (step : retireFetched.run s = .ok true t) :
    ∃ ev, observeFetched s pc = some ev ∧ ev.pc = pc := by
  unfold retireFetched at step
  rw [run_bind] at step
  cases found : (fetch ()).run s with
  | error err after => rw [found] at step; cases step
  | ok raw after =>
    rw [found] at step
    cases raw with
    | F_RVC word =>
      change (encdec_compressed_backwards word >>= retireDecoded 2).run after = _ at step
      rw [run_bind] at step
      cases decode : (encdec_compressed_backwards word).run after with
      | error err decoded => rw [decode] at step; cases step
      | ok instr decoded =>
        exact ⟨scalarAccess decoded pc 2 (observedScalar instr),by simp only [observeFetched,found,decode],by cases observedScalar instr <;> rfl⟩
    | F_Base word =>
      change (encdec_backwards word >>= retireDecoded 4).run after = _ at step
      rw [run_bind] at step
      cases decode : (encdec_backwards word).run after with
      | error err decoded => rw [decode] at step; cases step
      | ok instr decoded =>
        exact ⟨scalarAccess decoded pc 4 (observedScalar instr),by simp only [observeFetched,found,decode],by cases observedScalar instr <;> rfl⟩
    | _ => cases step

theorem observe_history {s t : Machine} {base : Address} {pcs : List Address}
    (history : NativeSteps base s pcs t) :
    ∃ events, ObservedSteps base s events t ∧ events.map PublicAccess.pc = pcs := by
  induction history with
  | done => exact ⟨[],.done _,rfl⟩
  | snoc _ atPC inside native ih =>
    obtain ⟨events,earlier,recorded⟩ := ih
    obtain ⟨ev,fetched,pc⟩ := observe_success (pc:=_) native
    exact ⟨events ++ [ev],.snoc earlier (by rw [pc]; exact atPC) (by rw [pc]; exact inside)
      (by rw [pc]; exact fetched) native,by simp only [List.map_append,recorded,List.map_cons,List.map_nil,pc]⟩

theorem ObservedSteps.unique {base : Address} {s t u : Machine} {left right : List PublicAccess}
    (a : ObservedSteps base s left t) (b : ObservedSteps base s right u)
    (count : left.length = right.length) : left = right := by
  induction a generalizing right u with
  | done =>
    have zero : right.length = 0 := count.symm
    exact (List.length_eq_zero_iff.mp zero).symm
  | @snoc first last ev events run atPC _ observation _ ih =>
    cases b with
    | done => simp at count
    | @snoc second _ event rest other atPC' _ observation' _ =>
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at count
      have prior := ih other count
      have runs : RunsFor base events.length s second := count.symm ▸ other.monitored
      have machine := run.monitored.deterministic runs
      subst second
      have pc := Option.some.inj (atPC.symm.trans atPC')
      rw [← pc,observation] at observation'
      rw [prior,Option.some.inj observation']

def Completed (base link : Address) (s t : Machine) (events : List PublicAccess) : Prop :=
  ObservedSteps base s events t ∧ t.regs.get? .PC = some link ∧ ¬ (textRegion base).Contains link

theorem Completed.unique {base link : Address} {s t u : Machine} {left right : List PublicAccess}
    (a : Completed base link s t left) (b : Completed base link s u right) :
    t = u ∧ left = right := by
  have ⟨same,states⟩ := a.1.monitored.single_exit b.1.monitored a.2.1 b.2.1 a.2.2
  exact ⟨states,a.1.unique b.1 same⟩

theorem replay_observed_return {p : Placement} {s : Machine} {base input output link capacity : Address}
    {bytes : List (BitVec 8)} (grant : FunctionalGrant p s base input output link capacity bytes)
    (caller : ¬ (textRegion base).Contains link) :
    let result := reference bytes capacity.toNat
    ∃ events final, events.length ≤ 44 * bytes.length + 80 ∧ Completed base link s final events ∧
      final.regs.get? .x2 = some (Discv5.Bucket.RISCV64.stackPointer s) ∧
      final.regs.get? .x10 = some result.status ∧
      final.mem = callerMemory p (spilled p s base 13).mem output result ∧ SavedPreserved s final := by
  obtain ⟨pcs,final,bound,history,_,pc,sp,status,mem,saved⟩ := replay_first_return grant caller
  obtain ⟨events,observed,mapped⟩ := observe_history history
  have size := congrArg List.length mapped
  rw [List.length_map] at size
  exact ⟨events,final,by rw [size]; exact bound,⟨observed,pc,caller⟩,sp,status,mem,saved⟩

end Discv5.ENRTextDecode.RISCV64
