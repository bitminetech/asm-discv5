import ImportedProofs.Secp256k1Verify.X86_64.PrepareStage
import ImportedProofs.Secp256k1Verify.X86_64.DecisionPath
import ImportedProofs.Secp256k1Verify.X86_64.LiftPoint
import ImportedProofs.Secp256k1Verify.X86_64.RejectS

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (parent_trace_length)
open Secp256k1LiftX (liftX ProjectivePoint)
open Secp256k1LiftX.X86_64 (maxSteps)
open Secp256k1PointDouble (FieldElement)
open Secp256k1PointAdd (affine)
open Secp256k1PointAdd.X86_64 (pointAt)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def acceptedBound : Nat := maxSteps + 40 + 28 + 28 + 40 + 7 * scalarCost + inverseCost + pointCost + 24 + 10

private theorem subset_frame {s : Cpu} {a : Authority} (h : Entry s a)
    (off n lo bytes : Nat) (lower : lo ≤ off) (upper : off+n ≤ lo+bytes) (fits : lo+bytes ≤ 1808)
    {p : Val} (outside : ¬ (regionSlice (stack s) lo bytes).Contains p) :
    ¬ (regionSlice (stack s) off n).Contains p := fun hit =>
  outside (regionSlice_subset _ off n lo bytes h.stackRead.extent lower upper (by exact fits) p hit)

private theorem Entry.keep_key {s l v w x : Cpu} {a : Authority} (h : Entry s a)
    (gate : STest s l v) (hash : HashPrepared s v w) (prepared : PreparedScalars s w x)
    {m : Cpu} (scalar : ComputedScalars s x m (rValue s) (sValue s) (hashValue s))
    (old : LocalPoint s l 0) :
    LocalPoint s m 0 ∧ pointAt m.mem (pointSlot s 0 96).base = pointAt l.mem (pointSlot s 0 96).base := by
  have preserved := h.point_unchanged 0 (by decide) (u := l) (t := m) (by
    intro p hit
    have aside (off bytes : Nat) (first : 1016 ≤ off) (last : off+bytes ≤ 1808) :
        ¬ (regionSlice (stack s) off bytes).Contains p := fun change =>
      regionSlices_disjoint _ 920 96 off bytes h.stackRead.extent first (by exact last) p ⟨hit,change⟩
    have work : ¬ (inverseWork s).Contains p := fun wrote =>
      regionSlices_disjoint _ 736 184 920 96 h.stackRead.extent (by decide) (by change _ ≤ 1808; decide) p ⟨wrote,hit⟩
    exact (scalar.frame p work (aside 1560 128 (by decide) (by decide))).trans
      ((prepared.frame p (aside 1016 96 (by decide) (by decide)) (aside 1688 64 (by decide) (by decide))).trans
        ((hash.frame p (aside 1496 64 (by decide) (by decide))).trans
          (gate.changes p (aside 1464 32 (by decide) (by decide))))))
  exact ⟨⟨preserved.2.mpr old.reduced, preserved.1.symm ▸ old.valid⟩,preserved.1⟩

private theorem Entry.keep_generator {s x m w : Cpu} {a : Authority} (h : Entry s a)
    (prepared : PreparedScalars s w x)
    (scalar : ComputedScalars s x m (rValue s) (sValue s) (hashValue s)) :
    LocalPoint s m 96 ∧ pointAt m.mem (pointSlot s 96 96).base = generatorProjective := by
  have preserved := h.point_unchanged 96 (by decide) (u := x) (t := m) (by
    intro p hit
    exact scalar.frame p
      (fun wrote => regionSlices_disjoint _ 736 184 1016 96 h.stackRead.extent
        (by decide) (by change _ ≤ 1808; decide) p ⟨wrote,hit⟩)
      (fun wrote => regionSlices_disjoint _ 1016 96 1560 128 h.stackRead.extent
        (by decide) (by change _ ≤ 1808; decide) p ⟨hit,wrote⟩))
  exact ⟨⟨preserved.2.mpr prepared.generator.reduced, preserved.1.symm ▸ prepared.generator.valid⟩,
    preserved.1.trans prepared.generatorValue⟩

noncomputable def acceptedResult (s : Cpu) (p : ProjectivePoint) : Bool :=
  checkPoint (rValue s) (verificationPoint (some ((p.x : FieldElement), (p.y : FieldElement)))
    (((hashValue s : ZMod order) * inverse (sValue s)).val)
    (((rValue s : ZMod order) * inverse (sValue s)).val))

def AcceptedTrace (s u : Cpu) (auth : Authority) (events : List Event) : Prop :=
  ∃ l prev v w x m n e₁ e₂ e₃ e₄ e₅ e₆ e₇,
    RGateTrace s l auth e₁ ∧ RTest s l prev ∧ SObserved s prev e₂ ∧ HashTrace s v e₃ ∧
    PrepareTrace s w e₄ ∧ ScalarsTrace s x e₅ ∧ PointsTrace s m auth e₆ ∧ DecisionTrace s n e₇ ∧
    LocalTraceAt s u 0x453 ∧ u.regs.get .rbx = s.regs.get .rcx ∧
    events = ((((((e₁ ++ e₂) ++ e₃) ++ e₄) ++ e₅) ++ e₆) ++ e₇) ++ publishTrace u

theorem Entry.accepted_observed {s : Cpu} {a : Authority} (h : Entry s a) (curve : CurveConstants s)
    (fields : FieldConstants s) (scopeGrant : ScopedAuthority (scope s) a) (align : s.rip.toNat % 8 = 0)
    {p : ProjectivePoint} (key : liftX (inputTag s) (inputX s) = some p)
    (rPos : 0 < rValue s) (rBound : rValue s < order) (sPos : 0 < sValue s) (sBound : sValue s ≤ halfOrder) :
    ∃ u out events, LinkedReplay (fullFamily s.rip) a s events out ∧ Finished s u out ∧
      out.mem.readSize .q (s.regs.get .rcx) = (if acceptedResult s p then 1#64 else 0#64) ∧
      (∀ x, ¬ (stack s).Contains x → ¬ (output s).Contains x → out.mem.read x = s.mem.read x) ∧
      events.length ≤ acceptedBound ∧ AcceptedTrace s u a events := by
  have valid : liftX (inputTag s) (inputX s) ≠ none := by rw [key]; exact Option.some_ne_none _
  have good : ¬ (sValue s = 0 ∨ halfOrder < sValue s) := by omega
  have sigBound : sValue s < order := by
    have proper : halfOrder < order := by decide +kernel
    omega
  obtain ⟨l, prev, e₁, lift, first, r, seenR, n₁⟩ := h.r_gate_trace curve scopeGrant valid (Nat.ne_of_gt rPos)
  obtain ⟨v, e₂, second, gate, n₂, seenS⟩ := h.s_gate_observed curve first lift r rBound
  let lead := first.append second
  obtain ⟨w,e₃,third,hash,n₃,seenHash⟩ := h.hash_stage_observed curve lead lift gate good
  let through := (widen_replay lead).append third
  obtain ⟨x,e₄,fourth,prepared,n₄,seenPrepare⟩ := h.prepare_stage_observed curve through hash
  obtain ⟨m,e₅,fifth,scalar,n₅,seenScalars⟩ := h.computeScalars_observed curve (through.append fourth)
    prepared.state prepared.pc prepared.inputs rBound sPos sigBound
  have keyGeometry := lift.localPoint h key
  have pub := h.keep_key gate hash prepared scalar keyGeometry.1
  have generator := h.keep_generator prepared scalar
  let pubPoint := pointAt l.mem (pointSlot s 0 96).base
  obtain ⟨n,e₆,sixth,point,n₆,seenPoints⟩ := h.compute_point_observed ((through.append fourth).append fifth)
    scalar.pc scalar.state align fields generator.1 pub.1 pubPoint generator.2 pub.2
    scalar.scalarG scalar.scalarQ scalar.signatureR
  have result := point.check rPos
  have semantic : decide (localWord s n 480 % order = rValue s) = acceptedResult s p := by
    rw [result]
    unfold acceptedResult pubPoint
    rw [keyGeometry.2]
  obtain ⟨u,e₇,seventh,decision,n₇,seenDecision⟩ := h.decide_point_observed curve (((through.append fourth).append fifth).append sixth)
    point.pc point.state point.signatureR semantic
  let history := ((((through.append fourth).append fifth).append sixth).append seventh)
  have frame (addr : Val) (outside : ¬ (regionSlice (stack s) 0 1760).Contains addr) :
      u.mem.read addr = l.mem.read addr := by
    rw [decision.memory,
      point.frame addr (subset_frame h 0 920 0 1760 (by decide) (by decide) (by decide) outside)
        (subset_frame h 1112 352 0 1760 (by decide) (by decide) (by decide) outside),
      scalar.frame addr (subset_frame h 736 184 0 1760 (by decide) (by decide) (by decide) outside)
        (subset_frame h 1560 128 0 1760 (by decide) (by decide) (by decide) outside),
      prepared.frame addr (subset_frame h 1016 96 0 1760 (by decide) (by decide) (by decide) outside)
        (subset_frame h 1688 64 0 1760 (by decide) (by decide) (by decide) outside),
      hash.frame addr (subset_frame h 1496 64 0 1760 (by decide) (by decide) (by decide) outside),
      gate.changes addr (subset_frame h 1464 32 0 1760 (by decide) (by decide) (by decide) outside)]
  have includes := regionSlice_inside (stack s) 0 1760 h.stackRead.extent (by change _ ≤ 1808; decide)
  have returnLink := h.frame_link (fun addr hit => frame addr (fun change => h.stack_link addr ⟨includes addr change,hit⟩))
    (h.lift_return_link lift)
  have saved := h.frame_saved (fun addr hit => frame addr (fun change =>
    regionSlices_disjoint _ 0 1760 1760 48 h.stackRead.extent (by decide) (by change _ ≤ 1808; decide) addr ⟨change,hit⟩))
    (h.lift_return_saved lift)
  obtain ⟨tail,done⟩ := h.publish_and_leave decision.pc decision.live decision.stack decision.output returnLink saved
    (history.keeps_code (h.executable .verify) (h.code .verify))
  refine ⟨u, finished u, _, history.append (widen_replay tail), done,
    done.resultWord.trans decision.verdict, ?_, ?_,
    ⟨l,prev,v,w,x,m,n,e₁,e₂,e₃,e₄,e₅,e₆,e₇,seenR,r,seenS,seenHash,seenPrepare,seenScalars,
      seenPoints,seenDecision,⟨decision.pc,decision.stack,decision.live⟩,decision.output,rfl⟩⟩
  · intro addr noStack noOutput
    rw [done.memory addr noOutput, frame addr (fun changed => noStack (includes addr changed))]
    exact h.lift_return_outside lift addr noStack
  · simp only [List.length_append, publishTrace, parent_trace_length]
    change e₁.length + e₂.length + e₃.length + e₄.length + e₅.length + e₆.length + e₇.length + (2+8) ≤ acceptedBound
    unfold acceptedBound
    omega

theorem Entry.accepted {s : Cpu} {a : Authority} (h : Entry s a) (curve : CurveConstants s)
    (fields : FieldConstants s) (scopeGrant : ScopedAuthority (scope s) a) (align : s.rip.toNat % 8 = 0)
    {p : ProjectivePoint} (key : liftX (inputTag s) (inputX s) = some p)
    (rPos : 0 < rValue s) (rBound : rValue s < order) (sPos : 0 < sValue s) (sBound : sValue s ≤ halfOrder) :
    ∃ u out events, LinkedReplay (fullFamily s.rip) a s events out ∧ Finished s u out ∧
      out.mem.readSize .q (s.regs.get .rcx) = (if acceptedResult s p then 1#64 else 0#64) ∧
      (∀ x, ¬ (stack s).Contains x → ¬ (output s).Contains x → out.mem.read x = s.mem.read x) ∧
      events.length ≤ acceptedBound := by
  obtain ⟨u,out,events,replay,done,value,frame,bound,_⟩ :=
    h.accepted_observed curve fields scopeGrant align key rPos rBound sPos sBound
  exact ⟨u,out,events,replay,done,value,frame,bound⟩

end Discv5.Imported.Secp256k1Verify.X86_64
