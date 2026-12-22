import ImportedProofs.Discv5ENRDecode.ARM64CurveStart

namespace Discv5.ENRDecode.ARM64.Curve

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.LiftX Crypto.Secp256k1.LiftX.ARM64

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {b : BitVec 64} {s u v : State} {paint : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation} {i : CallIndex}

open Crypto.HMACSHA256.ARM64 (frameEnterEvents)
open Crypto.ARM64.Linked (LinkedExecution)

structure Data (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64)
    (s : State) : Prop where
  key : availableSpan paint known (inputBuffer s).base 33
  table : availableSpan paint known (modulusTable b).base 104
  seven : availableSpan paint known (sevenTable b).base 32
  exponent : availableSpan paint known (exponentTable b).base 32

theorem Data.later (d : Data paint known b s) (tr : List InstructionObservation) :
    Data paint (after known tr) b s :=
  ⟨availableSpan_after d.key _,availableSpan_after d.table _,availableSpan_after d.seven _,
    availableSpan_after d.exponent _⟩

theorem valid_key (ok : reference (inputBytes s) ≠ none) :
    accepted (keyTag s) ∧ keyX s < prime ∧ rootBit s = true := by
  rw [reference_input] at ok
  split at ok
  · rename_i h
    exact ⟨h.1,h.2.1,decide_eq_true h.2.2⟩
  · exact (ok rfl).elim

theorem supplied_point {keep : Bool}
    (d : Supply paint known b s (finishSlots [.localX] (actions true keep))) :
    availableSpan paint known (outputBuffer s).base 96 := by
  obtain ⟨x,y,z⟩ := point_slots keep
  have hx : availableSpan paint known ((outputBuffer s).base + BitVec.ofNat 64 0) 32 :=
    d.haveSlot _ x
  have hy : availableSpan paint known ((outputBuffer s).base + BitVec.ofNat 64 32) 32 :=
    d.haveSlot _ y
  have hz : availableSpan paint known ((outputBuffer s).base + BitVec.ofNat 64 64) 32 :=
    d.haveSlot _ z
  intro i fit
  by_cases first : i < 32
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at hx
    exact hx i first
  by_cases second : i < 64
  · have eq := hy (i-32) (by omega)
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le (by omega : 32 ≤ i)] at eq
    exact eq
  · have eq := hz (i-64) (by omega)
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le (by omega : 64 ≤ i)] at eq
    exact eq

attribute [local irreducible] reference rootBit Crypto.Secp256k1.LiftX.ARM64.parsed dispatch

theorem observed_access (c : Invocation b s) (d : Data paint known b s)
    (obs : Observed b s es) :
    ReplayReady paint known (es.map observationAccesses) ∧
    (reference (inputBytes s) ≠ none → availableSpan paint (after known es) (outputBuffer s).base 96) := by
  have start := start_access c d.key
  have dispatched := d.later (startTrace s)
  have range := range_access c dispatched.key dispatched.table
  cases obs with
  | badTag bad => exact ⟨start,fun h => (bad (valid_key h).1).elim⟩
  | badX _ bad =>
    rw [List.map_append,replayReady_append]
    exact ⟨⟨start,range⟩,fun h => (bad (valid_key h).2.1).elim⟩
  | @checked tag _ arithmetic recorded =>
    let front := startTrace s ++ rangeTrace s
    let staged := stageTrace (Crypto.Secp256k1.LiftX.ARM64.parsed s)
    obtain ⟨ready,written⟩ := liftLocalStoreAccess .coordinate (Crypto.Secp256k1.LiftX.ARM64.parsed s) paint (after known front)
    rw [(c.parse (c.tag_ok tag)).engine.regs.stack] at written
    have supply : Supply paint (after known (front ++ staged)) b s [.localX] := by
      have saved := d.later (front ++ staged)
      refine ⟨?_,saved.table,saved.seven,saved.exponent⟩
      intro q hit
      obtain rfl := List.mem_singleton.mp hit
      unfold after
      rw [List.map_append,replayWritten_append]
      exact fun j hj _ => written j hj
    obtain ⟨safe,point⟩ := supply.recorded recorded (checked_actions _ _)
    constructor
    · rw [List.map_append,replayReady_append]
      refine ⟨?_,safe⟩
      rw [List.map_append,replayReady_append]
      refine ⟨?_,ready⟩
      rw [List.map_append,replayReady_append]
      exact ⟨start,range⟩
    · intro ok
      rw [(valid_key ok).2.2] at point
      unfold after
      rw [List.map_append,replayWritten_append]
      exact supplied_point point

theorem observation_frame (c : Invocation b s) (obs : Observed b s es)
    (e : InstructionObservation) (he : e ∈ frameEnterEvents s.pc s.sp 96#64) : e ∈ es := by
  have f := frame_in c e he
  cases obs with
  | badTag => exact f
  | badX => exact List.mem_append_left _ f
  | checked => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ f))

theorem returned_access (c : Invocation b s) (d : Data paint known b s)
    (obs : Observed b s es) (path : LinkedExecution (imageAt b) s es u)
    (r : Result b s u) :
    ReplayReady paint known ((es ++ leaveTrace u).map observationAccesses) ∧
    (reference (inputBytes s) ≠ none →
      availableSpan paint (after known (es ++ leaveTrace u)) (outputBuffer s).base 96) := by
  obtain ⟨ok,point⟩ := observed_access c d obs
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  refine ⟨⟨ok,?_⟩,fun h => availableSpan_after (point h) _⟩
  unfold leaveTrace
  rw [(c.restore path r).2]
  apply keccakReadyWithReads
  intro e member a read _
  rcases List.mem_cons.mp member with rfl | later
  · exact False.elim (List.not_mem_nil read)
  · have stack : u.sp + 192#64 = s.sp - 96#64 := by rw [r.regs.stack,local_base]; bv_omega
    rw [stack] at later
    obtain ⟨prior,recorded,wrote⟩ := armFrameReturnReads s.pc _ _ _ _ _ later a read
    exact replayWritten_iff.mpr (.inr ⟨_,List.mem_map_of_mem (observation_frame c obs prior recorded),wrote⟩)

end Discv5.ENRDecode.ARM64.Curve
