import ImportedProofs.Secp256k1LiftX.X86_64.RootSquare
import ImportedProofs.Secp256k1LiftX.X86_64.FieldPublic
import ImportedProofs.Secp256k1LiftX.X86_64.EntryPublic
import ImportedProofs.Secp256k1LiftX.X86_64.PowerCost

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.P256.PointLoad.X86_64 (parent_trace_length fieldCode)
open Crypto.P256.ModPow.X86_64 (initialExp stepBound)
open Crypto.P256.ModMul.X86_64 (PublicPointers)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (PowerAdmission)

private theorem pc_same {base base' p q : Val} {width : Val}
    (left : p = base + width) (right : q = base' + width) (same : base = base') : p = q := by
  rw [left, right, same]

theorem PublicInputs.locations {s t u v : Cpu} (same : PublicInputs s t)
    (left : BodyContext s u) (right : BodyContext t v) (pc : u.rip = v.rip) : PublicLocations u v :=
  left.locations right pc same.stack same.output same.input same.pc

theorem PublicInputs.radicand_trace {s t : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b) (tag : recognizedTag (tagByte s))
    (reduced : (coordinate s).value < prime) (ready : RadicandReady s a) (peer : RadicandReady t b) :
    radicandTrace s = radicandTrace t := by
  have e := ready.stages
  have f := peer.stages
  have first := same.initial_trace h k tag reduced
  have encode := h.field_public (site := .encode) (u := initialized s) (v := initialized t) k same.pc e.initialContext f.initialContext
    (same.locations e.initialContext f.initialContext (pc_same e.initialPC f.initialPC same.pc))
    e.initialPC f.initialPC e.encode f.encode
  have square := h.field_public (site := .squareX) (u := encodedX s) (v := encodedX t) k same.pc e.encode.context f.encode.context
    (same.locations e.encode.context f.encode.context (pc_same e.encode.next f.encode.next same.pc))
    e.encode.next f.encode.next e.square f.square
  have cube := h.field_public (site := .cube) (u := squaredX s) (v := squaredX t) k same.pc e.square.context f.square.context
    (same.locations e.square.context f.square.context (pc_same e.square.next f.square.next same.pc))
    e.square.next f.square.next e.cube f.cube
  have add := h.field_public (site := .radicand) (u := cubedX s) (v := cubedX t) k same.pc e.cube.context f.cube.context
    (same.locations e.cube.context f.cube.context (pc_same e.cube.next f.cube.next same.pc))
    e.cube.next f.cube.next e.add f.add
  unfold radicandTrace
  rw [first, encode, square, cube, add]

private theorem power_public {base base' : Val} {u v : Cpu} {a b : Authority}
    (h : PowerAdmission base u a) (k : PowerAdmission base' v b) (same : base = base')
    (pointers : PublicPointers u v) (exponent : initialExp u = initialExp v)
    (link : returnPC u = returnPC v) : h.invocation.trace = k.invocation.trace := by
  subst base'
  exact h.invocation.public_trace ⟨pointers, exponent, link⟩

theorem PublicInputs.root_trace {s t : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b) (tag : recognizedTag (tagByte s))
    (reduced : (coordinate s).value < prime) (ready : RadicandReady s a) (peer : RadicandReady t b)
    (p : SquarePower s a) (q : SquarePower t b)
    (ctxP : BodyContext s p.invocation.returned) (ctxQ : BodyContext t q.invocation.returned)
    (pcP : p.invocation.returned.rip = s.rip + 0xf8#64) (pcQ : q.invocation.returned.rip = t.rip + 0xf8#64)
    (expP : initialExp (CallSite.candidate.enter (radicandState s)) = Secp256k1LiftX.sqrtExponent)
    (expQ : initialExp (CallSite.candidate.enter (radicandState t)) = Secp256k1LiftX.sqrtExponent)
    (squareP : FieldOutcome .squareY s p.invocation.returned a)
    (squareQ : FieldOutcome .squareY t q.invocation.returned b) :
    rootTrace p = rootTrace q := by
  have points := same.locations ready.context peer.context (pc_same ready.pc peer.pc same.pc)
  have call := CallSite.candidate.enter_public points ready.context.live peer.context.live
  have callP := CallSite.candidate.enter_effect ready.pc ready.context.live
    (h.near 0xde0 (by change _ < 0x14e8; decide))
  have callQ := CallSite.candidate.enter_effect peer.pc peer.context.live
    (k.near 0xde0 (by change _ < 0x14e8; decide))
  have link : returnPC (CallSite.candidate.enter (radicandState s)) =
      returnPC (CallSite.candidate.enter (radicandState t)) := by
    unfold returnPC
    rw [callP.link, callQ.link, same.pc]
  have base := congrArg (fun v => Routine.address v .power) same.pc
  have pointers : PublicPointers (CallSite.candidate.enter (radicandState s))
      (CallSite.candidate.enter (radicandState t)) := by
    apply CallSite.candidate.child_pointers points callP
    rw [same.pc]
    exact callQ
  have raised := power_public p q base pointers (expP.trans expQ.symm) link
  have square := h.field_public (site := .squareY) k same.pc ctxP ctxQ (same.locations ctxP ctxQ (pc_same pcP pcQ same.pc))
    pcP pcQ squareP squareQ
  unfold rootTrace
  rw [same.radicand_trace h k tag reduced ready peer, call, raised, square]

def rootLimit : Nat := enterCode.length + tagCode.length + coordinateCode.length + storeInput.length +
  5 + (fieldCode .mul).length + 5 + (fieldCode .mul).length + 5 + (fieldCode .mul).length +
  5 + (fieldCode .add).length + 5 + stepBound + 5 + (fieldCode .mul).length

set_option maxRecDepth 20000 in
theorem root_trace_bound {s : Cpu} {a : Authority} (c : SquarePower s a) : (rootTrace c).length ≤ rootLimit := by
  have prep : (CallSite.candidate.enterTrace (radicandState s)).length = 5 := by
    simp [CallSite.enterTrace, parent_trace_length, CallSite.prepare]
  have work := power_trace_bound c.invocation
  simp only [rootTrace, radicandTrace, initialTrace, coordinateTrace, tagTrace, List.length_append,
    parent_trace_length, CallSite.field_trace_length, prep, CallSite.fieldOp, rootLimit]
  omega

end Discv5.Imported.Secp256k1LiftX.X86_64
