import ImportedProofs.Secp256k1Verify.RISCV64.PointChain
import ImportedProofs.Secp256k1Verify.RISCV64.ScalarChain
import ImportedProofs.Secp256k1Verify.RISCV64.PrepareStage
import ImportedProofs.Secp256k1Verify.RISCV64.DecisionPath
import ImportedProofs.Secp256k1Verify.RISCV64.LiftPoint
import ImportedProofs.Secp256k1Verify.RISCV64.RejectS

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.RISCV64 (Access)
open Crypto.X25519.Invert.RISCV64 (observations)
open Secp256k1LiftX (liftX ProjectivePoint)
open Secp256k1LiftX.RISCV64 (stepBound)
open Secp256k1PointDouble (FieldElement)
open Secp256k1PointAdd (affine)
open Secp256k1PointMul.RISCV64 (pointAt)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def acceptedBound : Nat := stepBound + 200 + 180 + 250 + 42 + 7 * scalarCost + inverseCost + pointCost + 100 + 17

private theorem subset_frame {s : CPU} (h : Entry s)
    (off n lo bytes : Nat) (lower : lo ≤ off) (upper : off+n ≤ lo+bytes) (fits : lo+bytes ≤ 1936)
    {p : Addr} (outside : ¬ (regionSlice (stack s) lo bytes).Contains p) :
    ¬ (regionSlice (stack s) off n).Contains p := fun hit =>
  outside (regionSlice_subset _ off n lo bytes h.stackRead.extent lower upper (by exact fits) p hit)

private theorem Entry.keep_key {s l w x : CPU} (h : Entry s)
    (hash : HashPrepared s l w) (prepared : PreparedScalars s w x)
    {m : CPU} (scalar : ComputedScalars s x m (rValue s) (sValue s) (hashValue s))
    (old : LocalPoint s l 0) :
    LocalPoint s m 0 ∧ pointAt m.mem (pointSlot s 0 96).base = pointAt l.mem (pointSlot s 0 96).base := by
  have preserved := h.point_unchanged 0 (by decide) (u := l) (t := m) (by
    intro p hit
    have aside (off bytes : Nat) (first : 1088 ≤ off) (last : off+bytes ≤ 1936) :
        ¬ (regionSlice (stack s) off bytes).Contains p := fun change =>
      regionSlices_disjoint _ 992 96 off bytes h.stackRead.extent first (by exact last) p ⟨hit,change⟩
    have work : ¬ (inverseWork s).Contains p := fun wrote =>
      regionSlices_disjoint _ 784 208 992 96 h.stackRead.extent (by decide) (by change _ ≤ 1936; decide) p ⟨wrote,hit⟩
    have scalars := scalar.frame p work (aside 1632 128 (by decide) (by decide))
    have setup := prepared.frame p (aside 1088 96 (by decide) (by decide)) (aside 1760 64 (by decide) (by decide))
    have hashing := hash.frame p (aside 1536 96 (by decide) (by decide))
    exact scalars.trans (setup.trans hashing))
  exact ⟨⟨preserved.2.mpr old.reduced, preserved.1.symm ▸ old.valid⟩,preserved.1⟩

private theorem Entry.keep_generator {s x m w : CPU} (h : Entry s)
    (prepared : PreparedScalars s w x)
    (scalar : ComputedScalars s x m (rValue s) (sValue s) (hashValue s)) :
    LocalPoint s m 96 ∧ pointAt m.mem (pointSlot s 96 96).base = generatorProjective := by
  have preserved := h.point_unchanged 96 (by decide) (u := x) (t := m) (by
    intro p hit
    exact scalar.frame p
      (fun wrote => regionSlices_disjoint _ 784 208 1088 96 h.stackRead.extent
        (by decide) (by change _ ≤ 1936; decide) p ⟨wrote,hit⟩)
      (fun wrote => regionSlices_disjoint _ 1088 96 1632 128 h.stackRead.extent
        (by decide) (by change _ ≤ 1936; decide) p ⟨hit,wrote⟩))
  exact ⟨⟨preserved.2.mpr prepared.generator.reduced, preserved.1.symm ▸ prepared.generator.valid⟩,
    preserved.1.trans prepared.generatorValue⟩

noncomputable def acceptedResult (s : CPU) (p : ProjectivePoint) : Bool :=
  checkPoint (rValue s) (verificationPoint (some ((p.x : FieldElement), (p.y : FieldElement)))
    (((hashValue s : ZMod order) * inverse (sValue s)).val)
    (((rValue s : ZMod order) * inverse (sValue s)).val))

def AcceptedTrace (s u : CPU) (events : List (List Access)) : Prop :=
  ∃ l prev v w x m n e₁ e₂ e₅ e₆,
    RGateTrace s l e₁ ∧ RTest s l prev ∧ SObserved s prev e₂ ∧ STest s l v ∧
    HashPrepared s l w ∧ ScalarState s n ∧ n.pc = s.pc + 0x652#64 ∧
    ScalarsTrace s x e₅ ∧ PointsTrace s m e₆ ∧
    u.pc = s.pc + 0x70e#64 ∧ u.reg 2 = s.reg 2 - 944#64 ∧ u.reg 20 = s.reg 13 ∧
    events = ((((((e₁ ++ e₂) ++ hashTrace v) ++ observations prepareData w) ++ e₅) ++ e₆) ++
      decisionTrace n) ++ publishTrace u

theorem CallableEntry.accepted_observed {s : CPU} (c : CallableEntry s) (curve : CurveConstants s)
    {p : ProjectivePoint} (key : liftX (inputTag s) (inputX s) = some p)
    (rPos : 0 < rValue s) (rBound : rValue s < order) (sPos : 0 < sValue s) (sBound : sValue s ≤ halfOrder) :
    ∃ u out events, Replay (images s.pc) s events out ∧ Finished s u out ∧
      out.mem.read64 (s.reg 13) = (if acceptedResult s p then 1#64 else 0#64) ∧
      (∀ x, ¬ (stack s).Contains x → ¬ (destination s).Contains x → out.mem.cells x = s.mem.cells x) ∧
      events.length ≤ acceptedBound ∧ AcceptedTrace s u events := by
  let h := c.geometry
  have valid : liftX (inputTag s) (inputX s) ≠ none := by rw [key]; exact Option.some_ne_none _
  have good : ¬ (sValue s = 0 ∨ halfOrder < sValue s) := by omega
  have sigBound : sValue s < order := by
    have proper : halfOrder < order := by decide +kernel
    omega
  obtain ⟨l, prev, e₁, lift, first, r, seenR, n₁⟩ := c.r_gate_trace curve valid (Nat.ne_of_gt rPos)
  obtain ⟨v, e₂, second, gate, n₂, seenS⟩ := h.s_gate_observed curve first lift r rBound
  let lead := first.append second
  obtain ⟨w,third,hash,n₃⟩ := h.hash_stage_observed curve lead lift gate good
  let through := lead.append third
  obtain ⟨x,fourth,prepared,n₄⟩ := h.prepare_stage_observed curve through hash
  obtain ⟨m,e₅,fifth,scalar,n₅,seenScalars⟩ := c.computeScalars_observed curve (through.append fourth)
    prepared.state prepared.pc prepared.inputs rBound sPos sigBound
  have keyGeometry := lift.localPoint key
  have pub := h.keep_key hash prepared scalar keyGeometry.1
  have generator := h.keep_generator prepared scalar
  let pubPoint := pointAt l.mem (pointSlot s 0 96).base
  obtain ⟨n,e₆,sixth,point,n₆,seenPoints⟩ := c.compute_point_observed ((through.append fourth).append fifth)
    scalar.pc scalar.state curve generator.1 pub.1 pubPoint generator.2 pub.2
    scalar.scalarG scalar.scalarQ scalar.signatureR
  have result := point.check rPos
  have semantic : decide (localWord s n 480 % order = rValue s) = acceptedResult s p := by
    rw [result]
    unfold acceptedResult pubPoint
    rw [keyGeometry.2]
  obtain ⟨u,seventh,decision,n₇⟩ := h.decide_point_observed curve (((through.append fourth).append fifth).append sixth)
    point.pc point.state point.signatureR semantic
  let history := ((((through.append fourth).append fifth).append sixth).append seventh)
  have frame (addr : Addr) (outside : ¬ (regionSlice (stack s) 0 1824).Contains addr) :
      u.mem.cells addr = l.mem.cells addr := by
    rw [decision.memory,
      point.frame addr (subset_frame h 0 992 0 1824 (by decide) (by decide) (by decide) outside)
        (subset_frame h 1184 352 0 1824 (by decide) (by decide) (by decide) outside),
      scalar.frame addr (subset_frame h 784 208 0 1824 (by decide) (by decide) (by decide) outside)
        (subset_frame h 1632 128 0 1824 (by decide) (by decide) (by decide) outside),
      prepared.frame addr (subset_frame h 1088 96 0 1824 (by decide) (by decide) (by decide) outside)
        (subset_frame h 1760 64 0 1824 (by decide) (by decide) (by decide) outside),
      hash.frame addr (subset_frame h 1536 96 0 1824 (by decide) (by decide) (by decide) outside)]
  have includes := regionSlice_inside (stack s) 0 1824 h.stackRead.extent (by change _ ≤ 1936; decide)
  have saved := h.frame_saved (fun addr hit => frame addr (fun change =>
    regionSlices_disjoint _ 0 1824 1824 104 h.stackRead.extent (by decide) (by change _ ≤ 1936; decide) addr ⟨change,hit⟩))
    (h.lift_return_saved lift)
  obtain ⟨tail,done⟩ := h.publish_and_leave history decision.pc decision.stack decision.output saved
  refine ⟨u, finished u, _, history.append tail, done,
    done.resultWord.trans decision.verdict, ?_, ?_,
    ⟨l,prev,v,w,x,m,n,e₁,e₂,e₅,e₆,seenR,r,seenS,gate,hash,point.state,point.pc,
      seenScalars,seenPoints,decision.pc,decision.stack,decision.output,rfl⟩⟩
  · intro addr noStack noOutput
    rw [done.memory addr noOutput, frame addr (fun changed => noStack (includes addr changed))]
    exact h.lift_return_outside lift addr noStack
  · simp only [List.length_append, publishTrace, observations_length]
    change e₁.length + e₂.length + (hashTrace v).length + prepareData.length + e₅.length + e₆.length + (decisionTrace n).length + (2+15) ≤ acceptedBound
    rw [observations_length] at n₄
    unfold acceptedBound
    omega

theorem CallableEntry.accepted {s : CPU} (c : CallableEntry s) (curve : CurveConstants s)
    {p : ProjectivePoint} (key : liftX (inputTag s) (inputX s) = some p)
    (rPos : 0 < rValue s) (rBound : rValue s < order) (sPos : 0 < sValue s) (sBound : sValue s ≤ halfOrder) :
    ∃ u out events, Replay (images s.pc) s events out ∧ Finished s u out ∧
      out.mem.read64 (s.reg 13) = (if acceptedResult s p then 1#64 else 0#64) ∧
      (∀ x, ¬ (stack s).Contains x → ¬ (destination s).Contains x → out.mem.cells x = s.mem.cells x) ∧
      events.length ≤ acceptedBound := by
  obtain ⟨u,out,events,replay,done,value,frame,bound,_⟩ :=
    c.accepted_observed curve key rPos rBound sPos sBound
  exact ⟨u,out,events,replay,done,value,frame,bound⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
