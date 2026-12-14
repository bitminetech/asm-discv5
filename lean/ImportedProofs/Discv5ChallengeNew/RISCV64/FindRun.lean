import ImportedProofs.Discv5ChallengeNew.RISCV64.FindInterleaved

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_byte_result load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

open Discv5.Reseed.RISCV64 (UserDecodeProfile)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SetEndpoint.RISCV64 (decodeGPR_put_pc)
open Discv5.NodeAdd.RISCV64 (retireScalar successful_scalar_retirement)
open Discv5.Reseed.RISCV64 (PeerWrite TranslatedMemory applyPeer applyHistory applyHistory_regs)

variable {p : Placement} {initial s t : Machine} {width : Nat} {base pc : Address} {op : instruction}
  {layout : TranslatedMemory} {ordinary : Address → Prop}

open Crypto.RISCV64.SailPort (stepScalar)
open Discv5.NodeFind.RISCV64.FindTrace (Precise)

inductive LookupRun (layout : TranslatedMemory) (ordinary : Address → Prop) (base : Address) :
    Machine → List (Option (PeerWrite layout ordinary)) → List instruction →
    List Discv5.NodeFind.RISCV64.Access → Machine → Prop where
  | done (s) : LookupRun layout ordinary base s [] [] [] s
  | next {s t u w ws i code e tr}
      (first : LookupStep base (applyPeer s w) t i e)
      (rest : LookupRun layout ordinary base t ws code tr u) :
      LookupRun layout ordinary base s (w :: ws) (i :: code) (e :: tr) u

theorem LookupRun.prefix {stop : Address} {ws code tr}
    (path : LookupRun layout ordinary base s ws code tr t)
    (caller : ∀ site ∈ Discv5.NodeFind.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (child : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites, target base + BitVec.ofNat 64 site.offset ≠ stop) :
    NativePrefix layout ordinary stop s ws code t := by
  induction path with
  | done => exact .done _
  | @next before after final w ws i code e tr first rest ih =>
    have preserve : (applyPeer before w).regs = before.regs := by cases w <;> rfl
    cases first with
    | caller site hit pc step =>
      rw [preserve] at pc
      exact .retire (fun eq => caller site hit (Option.some.inj (pc.symm.trans eq))) step ih
    | compare site hit pc step =>
      rw [preserve] at pc
      exact .retire (fun eq => child site hit (Option.some.inj (pc.symm.trans eq))) step ih

theorem find_scheduled {stop : Address} {trace}
    (ctx : FindContext layout ordinary p initial base)
    (path : Discv5.NodeFind.RISCV64.Replay base stop s trace t)
    (state : FindState p initial s) (grants : ∀ e ∈ trace, Precise p initial e)
    (ws past : List (Option (PeerWrite layout ordinary))) (count : ws.length = trace.length) :
    FindState p initial t ∧ ∃ code, LookupRun layout ordinary base (applyHistory past s)
      ws code trace (applyHistory (ws.reverse ++ past) t) := by
  induction path generalizing ws past with
  | done m =>
    have empty : ws = [] := List.eq_nil_of_length_eq_zero count
    subst ws
    exact ⟨state, [], .done _⟩
  | @caller s mid t tail site member pc _ _ _ retired _ ih =>
    cases ws with
    | nil => simp at count
    | cons w ws =>
      obtain ⟨next, step⟩ := find_caller_history member ctx state pc retired
        (grants _ (.head _)) (w :: past)
      obtain ⟨out, code, rest⟩ := ih next (fun e h => grants e (.tail _ h)) ws (w :: past)
        (by simpa using count)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨out, _, .next step rest⟩
  | @callee s mid t tail site member pc _ _ _ retired _ ih =>
    cases ws with
    | nil => simp at count
    | cons w ws =>
      obtain ⟨next, step⟩ := find_child_history member ctx state pc retired
        (grants _ (.head _)) (w :: past)
      obtain ⟨out, code, rest⟩ := ih next (fun e h => grants e (.tail _ h)) ws (w :: past)
        (by simpa using count)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨out, _, .next step rest⟩

theorem lookup_run (ctx : FindContext layout ordinary p initial base) (live : Populated initial)
    (ws : List (Option (PeerWrite layout ordinary))) (count : ws.length = (fullTrace p initial base).length) :
    ∃ last code, LookupRun layout ordinary base initial ws code (fullTrace p initial base)
      (applyHistory ws.reverse last) ∧ Completed base initial last (fullTrace p initial base) ∧
      FindState p initial last ∧ last.regs.get? .x10 = some (resultAddress p initial) ∧
      ABI initial last ∧ ws.length ≤ 133521 := by
  obtain ⟨last, tr, path, _, _, _⟩ :=
    _root_.RISCV64.discv5_node_find.equal.termination p initial base ctx.entry
  obtain ⟨_, rfl⟩ := verified_completed _root_.RISCV64.discv5_equal.equal ctx.entry path
  obtain ⟨state, code, run⟩ := find_scheduled ctx path.1 ⟨.refl p initial, live⟩
    (fun _ h => FindTrace.trace_granted ctx.entry h) ws [] count
  rw [List.append_nil] at run
  exact ⟨last, code, run, path, state,
    _root_.RISCV64.discv5_node_find.equal.reference p initial last base _ ctx.entry path,
    _root_.RISCV64.discv5_node_find.equal.abi p initial last base _ ctx.entry path,
    count ▸ trace_bound p initial base⟩

end Discv5.ChallengeNew.RISCV64
