import Proofs.Discv5IPFitsARM64SlotCall

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def countsLAN (s : State) (i : Nat) : Bool :=
  (policy s).limitLAN || !(slot s i).endpoint.isLAN

noncomputable def slotLANGateTrace (s : State) (i : Nat) : List Access :=
  [⟨sitePC s.pc 43, some (stateBase s + 0x828#64, 8), none⟩, event s.pc 44] ++
    if (policy s).limitLAN then [] else slotLANTrace s i ++ [event s.pc 47]

theorem slot_lan_gate {initial s : State} (callee : LANCall.Checked) (entry : Entry initial)
    (cursor : Cursor initial 43 s) {i : Nat} {counts : Counts}
    (listed : i < slots) (args : LoopArgs initial s i counts) (eligibleSlot : eligible initial i = true) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial (if countsLAN initial i then 48 else 53) t ∧ LoopArgs initial t i counts ∧
      trace.length ≤ 38 ∧ TraceGranted initial trace ∧ trace = slotLANGateTrace initial i := by
  let p := stateBase initial + 0x828#64
  have grant := policy_lan_word entry cursor.mem
  have readSafe : ReadGrant initial p 8 := grant_policy_shift (off := 32) (width := 8) entry (by decide)
  have safe := (TraceGranted.one (caller_read_granted entry 43 readSafe)).append (TraceGranted.plain entry 44)
  obtain ⟨loaded, c44⟩ := cursor.loadWordAt (j := 44) entry 9 27 0x828#64 p rfl (by decide)
    (by rw [args.args.base]) grant.1 rfl rfl
  let u := writeAt s 9 (s.mem.read64 p) (sitePC initial.pc 44)
  have tested : ((u.readReg .W64 (.gpr 9) == 0#64) != true) = (policy initial).limitLAN := by
    change ((u.readReg64 (.gpr 9) == 0#64) != true) = _
    rw [nonzero_test, write_same _ _ _ _ (by decide)]
    exact grant.2
  have argsU : LoopArgs initial u i counts := args.scratch 9 _ _ (by decide)
  cases config : (policy initial).limitLAN with
  | true =>
    obtain ⟨branch, next⟩ := c44.cbnzAt (j := 48) entry .W64 9 16 true rfl (tested.trans config) rfl
    have enabled : countsLAN initial i = true := by simp [countsLAN, config]
    rw [enabled]
    exact ⟨_, _, loaded.append branch, next, argsU.keep (fun _ _ _ => rfl), by change 2 ≤ 38; decide, safe, by simp [slotLANGateTrace, config, p, event]⟩
  | false =>
    obtain ⟨branch, c45⟩ := c44.cbnzAt (j := 45) entry .W64 9 16 false rfl (tested.trans config) rfl
    let v := u.setPC (sitePC initial.pc 45)
    have family : (slot initial i).endpoint.family = (candidate initial).family := by
      unfold eligible at eligibleSlot
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp eligibleSlot).2
    have argsV : LoopArgs initial v i counts := argsU.keep (fun _ _ _ => rfl)
    obtain ⟨w, trace, lan, c47, argsW, isLocal, bound, childSafe, childTrace⟩ :=
      slot_lan_call callee entry c45 listed argsV family
    have flag : ((w.readReg .W64 .x0 == 0#64) != true) = !(countsLAN initial i) := by
      change ((w.readReg64 .x0 == 0#64) != true) = _
      rw [nonzero_test, isLocal]
      simp [countsLAN, config]
    have target : BitVec.ofNat 64 (4 * (47 : Site).val) + (if !(countsLAN initial i) then 24#64 else 4#64) =
        BitVec.ofNat 64 (4 * (if countsLAN initial i then (48 : Site) else 53).val) := by
      cases countsLAN initial i <;> rfl
    obtain ⟨jump, next⟩ := c47.cbnzAt entry .W64 0 24 (!(countsLAN initial i)) rfl flag target
    refine ⟨_, _, loaded.append (branch.append (lan.append jump)), next, argsW.keep (fun _ _ _ => rfl), ?_, safe.append (childSafe.append (TraceGranted.plain entry 47)), by simp [slotLANGateTrace, config, p, event, childTrace]⟩
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
    omega

end Discv5.IPFits.ARM64
