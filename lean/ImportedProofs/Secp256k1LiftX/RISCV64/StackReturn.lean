import ImportedProofs.Secp256k1LiftX.RISCV64.StackBody

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.P256.ModPow.RISCV64 (run)

private theorem StackCursor.advance {s here next out : CPU} {seen fragment after : Trace}
    (c : EntryResources s) (path : StackCursor s here out seen (fragment ++ after))
    (known : Replay (images s.pc) here fragment next)
    (safety : StackReplay (images s.pc) (s.reg 2) here fragment next) :
    StackCursor s next out (seen ++ fragment) after := by
  obtain ⟨actual, first, rest⟩ := split_replay path.rest
  have eq := same_endpoint first known (unique_instruction c)
  exact ⟨path.stack.append safety, known.keeps_code path.code, eq ▸ rest⟩

private theorem StackCursor.candidate {s candidate out : CPU} {after : Trace}
    (c : EntryResources s) (k : Constants s) (radicand : RadicandReady s)
    (root : CandidateReady s (radicand.power_resources c k) candidate)
    (path : StackCursor s (computedRadicand s) out (radicandTrace s)
      ((observations CallSite.candidate.code (computedRadicand s) ++
        (radicand.power_resources c k).invocation.trace) ++ after)) :
    StackCursor s candidate out (candidateTrace s (radicand.power_resources c k)) after := by
  have whole : Replay (images s.pc) s
      (radicandTrace s ++ (observations CallSite.candidate.code (computedRadicand s) ++
        (radicand.power_resources c k).invocation.trace)) candidate := root.state.replay
  have power := stack_suffix c radicand.state.replay whole
  exact path.advance c power (power_call_stack c (radicand.power_resources c k) power)

private theorem StackCursor.square {s candidate out : CPU} {after : Trace}
    {resources : PowerResources s (computedRadicand s)}
    (c : EntryResources s) (root : CandidateReady s resources candidate)
    (checked : CandidateChecked s resources candidate)
    (path : StackCursor s candidate out (candidateTrace s resources)
      (FieldSite.squareY.call.fieldEvents FieldSite.squareY.op candidate ++
        (observations squareCode (writtenSquare candidate) ++ after))) :
    StackCursor s (passedGate candidate) out (squareTrace resources candidate) after := by
  let pointers : FieldPointers s candidate .squareY :=
    ⟨root.pc, root.state.stack, root.state.output, root.state.pool⟩
  have field := path.field c .squareY pointers
  exact (field.consume c (square_code_checked s.pc) (lift_pc checked.gatePC) checked.gateSP
    (by decide +kernel : scanStack squareCode 304#64 = some 304#64)).1

private theorem StackCursor.parity {s before out : CPU} {seen after : Trace}
    (c : EntryResources s) (ready : ParityReady s before seen)
    (pc : before.pc = s.pc + BitVec.ofNat 64 WriteSite.one.offset) (sp : before.reg 2 = s.reg 2 - 304#64)
    (path : StackCursor s before out seen (observations WriteSite.one.code before ++
      (FieldSite.decode.call.fieldEvents FieldSite.decode.op (storedOne before) ++
        (observations parityCode (decodedY before) ++ after)))) :
    StackCursor s (parityDecision before) out (parityTrace seen before) after := by
  have one := path.write c .one pc sp
  have field := one.field c .decode ready.decode
  exact (field.consume c (parity_code_checked s.pc) (lift_pc ready.gatePC) ready.gateSP
    (by decide +kernel : scanStack parityCode 304#64 = some 304#64)).1

private theorem StackCursor.sign {s before signed out : CPU} {seen chosen after : Trace}
    (c : EntryResources s) (ready : ParityReady s before seen) (publication : PublishReady s signed chosen)
    (sign : SignTrace s before seen chosen)
    (path : StackCursor s (parityDecision before) out (parityTrace seen before)
      ((if parityMatches s then [] else observations WriteSite.zero.code (parityDecision before) ++
        FieldSite.negate.call.fieldEvents FieldSite.negate.op (OperandSetup.zero.after (parityDecision before))) ++ after)) :
    StackCursor s signed out chosen after := by
  cases sign with
  | matched yes =>
    have phase : StackCursor s (parityDecision before) out (parityTrace seen before) after := by
      simpa only [if_pos yes, List.nil_append] using path
    exact (phase.stack.same_end c publication.state.replay) ▸ phase
  | negate no pointers =>
    have phase : StackCursor s (parityDecision before) out (parityTrace seen before)
        (observations WriteSite.zero.code (parityDecision before) ++
         (FieldSite.negate.call.fieldEvents FieldSite.negate.op (OperandSetup.zero.after (parityDecision before)) ++ after)) := by
      simpa only [if_neg no, List.append_assoc] using path
    have pc : (parityDecision before).pc = s.pc + BitVec.ofNat 64 WriteSite.zero.offset := by
      rw [ready.pc, if_neg no]; rfl
    have selected := (phase.write c .zero pc ready.state.stack).field c .negate pointers
    have exactPhase : StackCursor s (FieldSite.negate.fieldAfter (OperandSetup.zero.after (parityDecision before)))
        out (negativeTrace seen before) after := selected
    exact (exactPhase.stack.same_end c publication.state.replay) ▸ exactPhase

private theorem sign_shape {s before : CPU} {seen chosen : Trace} (sign : SignTrace s before seen chosen) :
    chosen = parityTrace seen before ++
      (if parityMatches s then [] else observations WriteSite.zero.code (parityDecision before) ++
        FieldSite.negate.call.fieldEvents FieldSite.negate.op (OperandSetup.zero.after (parityDecision before))) := by
  cases sign with
  | matched yes => simp only [if_pos yes, List.append_nil]
  | negate no _ => simp only [if_neg no, negativeTrace, List.append_assoc]

private theorem stack_bad_tag {s : CPU} (c : EntryResources s) (bad : ¬recognizedTag (tagInput s)) :
    ∃ events out, Replay (images s.pc) s events out ∧ SerialResult s out ∧ events.length ≤ stepBound ∧
      StackReplay (images s.pc) (s.reg 2) s events out := by
  change ¬ recognizedTag (s.mem.read8 (s.reg 11)) at bad
  obtain ⟨walk, rejected⟩ := malformed_tag_replay s c.ready c.frame c.input_not_saved c.linkEven bad
  have start := (StackCursor.start c walk).frame c
  have effect := tag_effect s c.input_not_saved
  have pc : (tagged s).pc = s.pc + BitVec.ofNat 64 0x2a8 := by rw [effect.pc, if_neg bad]
  have none : representedInput s = none := by
    unfold representedInput
    rw [invalid_encoding _ _ (fun h => bad ((recognized_nat (tagInput s)).mpr h.1))]
    rfl
  exact ⟨_, _, walk, rejected_result c rejected none, bare_exit_bound s, start.leave c pc effect.stack⟩

private theorem stack_bad_range {s : CPU} (c : EntryResources s) (k : Constants s)
    (tag : recognizedTag (tagInput s)) (range : ¬ (coordinateInput s).value < prime) :
    ∃ events out, Replay (images s.pc) s events out ∧ SerialResult s out ∧ events.length ≤ stepBound ∧
      StackReplay (images s.pc) (s.reg 2) s events out := by
  have bad : ¬(Crypto.Kzg.FrFromDigest.digestWords (tagged s).mem ((tagged s).reg 18 + 1#64)).value <
      (Crypto.P256.PointLoad.RISCV64.modulusWordsAt (tagged s)).value := by
    rwa [c.tagged_x, c.tagged_modulus, k.modulus]
  change recognizedTag (s.mem.read8 (s.reg 11)) at tag
  obtain ⟨walk, rejected⟩ := out_of_range_replay s c.ready c.frame c.coordinate c.input_not_saved c.linkEven tag bad
  have initial : StackCursor s s (run leaveCode (checked s)) []
      (frameTrace s ++ (observations coordinateCode (tagged s) ++ observations leaveCode (checked s))) := by
    simpa only [List.append_assoc] using StackCursor.start c walk
  have phase := (initial.frame c).coordinate c tag
  have effect := tag_effect s c.input_not_saved
  obtain ⟨pc, _, _, _, sp, _⟩ := coordinate_dispatch (tagged s)
  have exit : (checked s).pc = s.pc + BitVec.ofNat 64 0x2a8 := by
    change (run coordinateCode (tagged s)).pc = _
    rw [pc, if_neg bad, effect.pc, if_pos tag, BitVec.add_assoc]; rfl
  have none : representedInput s = none := by
    unfold representedInput
    rw [invalid_encoding _ _ (fun h => range h.2)]
    rfl
  exact ⟨_, _, walk, rejected_result c rejected none, coordinate_exit_bound s,
    phase.leave c exit (sp.trans effect.stack)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 11000000 in
private theorem stack_checked {s : CPU} (c : EntryResources s) (k : Constants s)
    (tag : recognizedTag (tagInput s)) (range : (coordinateInput s).value < prime) :
    ∃ events out, Replay (images s.pc) s events out ∧ SerialResult s out ∧ events.length ≤ stepBound ∧
      StackReplay (images s.pc) (s.reg 2) s events out := by
  let raw := compute_radicand c k tag range
  let resource := raw.power_resources c k
  obtain ⟨root, candidate⟩ := compute_candidate raw c k
  let checked := check_candidate candidate c k
  let b := passedGate root
  have encoded : ((tagInput s).toNat = 2 ∨ (tagInput s).toNat = 3) ∧ (coordinateInput s).value < prime :=
    ⟨(recognized_nat _).mp tag, range⟩
  have leading {out : CPU} {after : Trace}
      (walk : Replay (images s.pc) s (squareTrace resource root ++ after) out) :
      StackCursor s b out (squareTrace resource root) after := by
    have initial : StackCursor s s out [] (radicandTrace s ++
        ((observations CallSite.candidate.code (computedRadicand s) ++ resource.invocation.trace) ++
          (FieldSite.squareY.call.fieldEvents FieldSite.squareY.op root ++
            (observations squareCode (writtenSquare root) ++ after)))) := by
      simpa only [squareTrace, candidateTrace, List.append_assoc] using StackCursor.start c walk
    exact ((initial.radicand c k tag range raw).candidate c k raw candidate).square c candidate checked
  by_cases good : validRoot s
  · let parity := select_parity checked good c k
    obtain ⟨chosen, trace, ready, sign⟩ := select_sign parity c k
    let result := publish ready c k
    obtain ⟨walk, returns⟩ := result.state.exit c result.pc
    let after := observations WriteSite.result.code chosen ++ observations leaveCode (published chosen)
    have shaped := sign_shape sign
    have composed : Replay (images s.pc) s (trace ++ after) (run leaveCode (published chosen)) := by
      simpa only [List.append_assoc] using walk
    have leadPath : Replay (images s.pc) s (squareTrace resource root ++
        (observations WriteSite.one.code b ++ (FieldSite.decode.call.fieldEvents FieldSite.decode.op (storedOne b) ++
          (observations parityCode (decodedY b) ++
            ((if parityMatches s then [] else observations WriteSite.zero.code (parityDecision b) ++
              FieldSite.negate.call.fieldEvents FieldSite.negate.op (OperandSetup.zero.after (parityDecision b))) ++ after))))) (run leaveCode (published chosen)) := by
      rw [shaped] at composed
      simpa only [parityTrace, List.append_assoc] using composed
    have start := leading leadPath
    have onePC : b.pc = s.pc + BitVec.ofNat 64 WriteSite.one.offset := by
      rw [show b.pc = _ from checked.pc, if_pos good]; rfl
    have middle := start.parity c parity onePC checked.state.stack
    have signPath := middle.sign c parity ready sign
    have written := signPath.write c .result ready.pc ready.state.stack
    have safety := written.leave c result.pc result.state.stack
    have small : trace.length ≤ powerSteps + 2586 := by
      have signCost := sign_bound sign.shape
      change trace.length ≤ (parityTrace (squareTrace resource root) b).length + 80 at signCost
      have pCost := parity_bound (squareTrace resource root) b
      have sCost := square_bound resource root
      omega
    exact ⟨_, _, walk, serial_success_result returns result.state result.status _ result.result
      (serial_answer encoded good) ⟨tag, range⟩, publish_exit_bound chosen small, safety⟩
  · obtain ⟨out, walk, result, bound⟩ := serial_nonsquare checked c encoded good
    have exit : b.pc = s.pc + BitVec.ofNat 64 0x2a8 := by
      rw [show b.pc = _ from checked.pc, if_neg good]
    exact ⟨_, out, walk, result, bound, (leading walk).leave c exit checked.state.stack⟩

theorem serial_stack {s : CPU} (c : EntryResources s) (k : Constants s) :
    ∃ events out, Replay (images s.pc) s events out ∧ SerialResult s out ∧ events.length ≤ stepBound ∧
      StackReplay (images s.pc) (s.reg 2) s events out := by
  by_cases tag : recognizedTag (tagInput s)
  · by_cases range : (coordinateInput s).value < prime
    · exact stack_checked c k tag range
    · exact stack_bad_range c k tag range
  · exact stack_bad_tag c tag

theorem stack_bound {s out : CPU} {events : Trace} (c : EntryResources s) (k : Constants s)
    (continuation : ¬(imageAt s).Contains (s.reg 1)) (path : Replay (images s.pc) s events out) :
    (s.reg 2).toNat - 512 ≤ (out.reg 2).toNat ∧ (out.reg 2).toNat ≤ (s.reg 2).toNat ∧
      (out.reg 2).toNat % 16 = 0 := by
  obtain ⟨_, serial, walk, result, _, safe⟩ := serial_stack c.in_view k.in_view
  obtain ⟨_, native, effect, _⟩ := scoped_return_access walk result
  have physical := safe.transfer (fun fetched => ⟨_, fetched⟩)
    (Discv5.Imported.Secp256k1PointAffine.RISCV64.view_octets (scope s) s) native (unique_instruction c)
  exact (physical.prefix_endpoint c continuation effect.pc path).numeric c.stackSize c.stackAligned

end Discv5.Imported.Secp256k1LiftX.RISCV64
