import ImportedProofs.Secp256k1LiftX.X86_64.FieldStep
import ImportedProofs.Secp256k1LiftX.X86_64.LocalPublic
import Proofs.P256PointLoad.X86FieldTiming

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (dataEvents)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModMul.X86_64 (PublicPointers)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64 (fieldCode fieldRun leafTrace parentTrace child_public_leaf)
open Crypto.X86_64.Linked (CodeAuthority)

structure PublicLocations (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : s.regs.get .rbx = t.regs.get .rbx
  input : s.regs.get .rbp = t.regs.get .rbp
  table : s.regs.get .r15 = t.regs.get .r15

theorem BodyContext.locations {s t a b : Cpu} (left : BodyContext s a) (right : BodyContext t b)
    (pc : a.rip = b.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (output : s.regs.get .rdi = t.regs.get .rdi) (input : s.regs.get .rsi = t.regs.get .rsi)
    (base : s.rip = t.rip) : PublicLocations a b := by
  constructor
  · exact pc
  · rw [left.stack, right.stack, stack]
  · rw [left.output, right.output, output]
  · rw [left.input, right.input, input]
  · rw [left.table, right.table]
    change s.rip + 0x1358#64 = t.rip + 0x1358#64
    rw [base]

theorem CallSite.pointers_public (site : CallSite) {s t : Cpu} (same : PublicLocations s t) :
    site.pointers s = site.pointers t := by
  cases site <;> simp only [CallSite.pointers, same.pc, same.stack, same.output, same.table]

theorem CallSite.enter_public (site : CallSite) {s t : Cpu} (same : PublicLocations s t)
    (liveS : s.ms = none) (liveT : t.ms = none) : site.enterTrace s = site.enterTrace t := by
  have left := site.prepare_effect s liveS
  have right := site.prepare_effect t liveT
  have empty (u : Cpu) : dataEvents site.prepare u = some [] := by
    cases site <;> rfl
  have prep := parent_public (call_prepare_checked site) same.pc left.live right.live
    (by rw [empty, empty])
  unfold CallSite.enterTrace
  rw [prep, left.pc, right.pc, left.stack, right.stack, same.pc, same.stack]

theorem CallSite.child_pointers (site : CallSite) {base : Val} {s t : Cpu} (same : PublicLocations s t)
    (left : Called site base s (site.enter s)) (right : Called site base t (site.enter t)) :
    PublicPointers (site.enter s) (site.enter t) := by
  have ptr := site.pointers_public same
  constructor
  · rw [left.stack, right.stack, same.stack]
  · rw [left.destination, right.destination, ptr]
  · rw [left.left, right.left, ptr]
  · rw [left.right, right.right, ptr]
  · rw [left.modulus, right.modulus, same.table]

private theorem add_grants {a : Authority} {s : Cpu} {ops : List Instr}
    (checked : ops.all (fun i => Crypto.P256.ModAdd.X86_64.operationChecked i.op) = true)
    (data : Crypto.X86_64.LocalReplay.DataGrants a ops s) : Crypto.P256.ModAdd.X86_64.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have kind := Crypto.P256.ModAdd.X86_64.operation_checked checked.1
    obtain ⟨⟨events, seen, allowed⟩, tail⟩ := data
    exact ⟨⟨events, (Crypto.Kzg.FrMul.X86_64.base_accesses s i kind).symm.trans seen, allowed⟩, ih checked.2 tail⟩

private theorem add_trace {bytes : List (Array UInt8)} {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Crypto.X86_64.Event}
    (path : Crypto.P256.ModAdd.X86_64.Replay bytes base a s ops events t) :
    events = Crypto.X86_64.LocalReplay.observe ops s := by
  induction path with
  | nil => rfl
  | @step s t i rest events data live fetched kind seen grants tail ih =>
    have observed := (Crypto.Kzg.FrMul.X86_64.base_accesses s i kind).trans seen
    simp only [Crypto.X86_64.LocalReplay.observe, Crypto.Kzg.FrMul.X86_64.observe, observed, Option.getD_some, ← ih]

set_option maxRecDepth 19500 in
set_option maxHeartbeats 9500000 in
theorem leaf_public {base : Val} {a b : Authority} {s t : Cpu} (op : FieldOp)
    (left : LeafReady base a op s) (right : LeafReady base b op t) (same : PublicPointers s t) :
    leafTrace op s = leafTrace op t := by
  have claim (op : FieldOp) (nonmul : op = .add ∨ op = .sub)
      (left : LeafReady base a op s) (right : LeafReady base b op t) :
      leafTrace op s = leafTrace op t := by
    let image := (fieldRoutine op).bytes
    let location := (fieldRoutine op).address base
    have checked : Crypto.P256.ModAdd.X86_64.checkFragment image 0 (fieldCode op) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have safe : (fieldCode op).all (fun i => Crypto.P256.ModAdd.X86_64.operationChecked i.op) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have path : Crypto.P256.ModAdd.X86_64.checkedPath (fieldCode op) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have codeA : Crypto.Poly1305.X86_64.CodeAuthority image location a := ⟨left.code.code, left.code.separate⟩
    have codeB : Crypto.Poly1305.X86_64.CodeAuthority image location b := ⟨right.code.code, right.code.separate⟩
    obtain ⟨eventsA, traceA⟩ := Crypto.P256.ModAdd.X86_64.fragment_replay checked (by simpa using left.entry)
      left.loaded codeA (add_grants safe left.data) left.live
    obtain ⟨eventsB, traceB⟩ := Crypto.P256.ModAdd.X86_64.fragment_replay checked (by simpa using right.entry)
      right.loaded codeB (add_grants safe right.data) right.live
    exact (add_trace traceA).symm.trans ((traceA.public_trace traceB path
      (child_public_leaf (left.entry.trans right.entry.symm) same)).trans (add_trace traceB))
  cases op
  · exact Crypto.P256.ModMul.X86_64.public_trace left.entry right.entry (left.mul rfl) (right.mul rfl) same
  · exact claim .add (.inl rfl) left right
  · exact claim .sub (.inr rfl) left right

theorem Invocation.field_public {s t u v : Cpu} {a b : Authority} {site : CallSite}
    (h : Invocation s a) (k : Invocation t b) (base : s.rip = t.rip)
    (ctxU : BodyContext s u) (ctxV : BodyContext t v) (same : PublicLocations u v)
    (atU : u.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (atV : v.rip = t.rip + BitVec.ofNat 64 site.startOffset)
    (left : FieldOutcome site s u a) (right : FieldOutcome site t v b) :
    site.fieldTrace u = site.fieldTrace v := by
  have targetU := h.near site.targetOffset (by change site.targetOffset < 0x14e8; cases site <;> decide)
  have targetV := k.near site.targetOffset (by change site.targetOffset < 0x14e8; cases site <;> decide)
  have l := site.enter_effect atU ctxU.live targetU
  have r := site.enter_effect atV ctxV.live targetV
  rw [← base] at r
  have ready : LeafReady s.rip (Discv5.Imported.Secp256k1PointAffine.X86_64.restrictAuthority (scope t) b) site.fieldOp (site.enter v) := by
    rw [base]
    exact right.ready
  unfold CallSite.fieldTrace
  rw [site.enter_public same ctxU.live ctxV.live,
    leaf_public _ left.ready ready (site.child_pointers same l r)]

private theorem leaf_length (ops : List Instr) (s : Cpu) :
    (Crypto.X86_64.LocalReplay.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.X86_64.LocalReplay.observe, Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]

theorem CallSite.field_trace_length (site : CallSite) (s : Cpu) :
    (site.fieldTrace s).length = 5 + (fieldCode site.fieldOp).length := by
  have size : site.prepare.length = 4 := by cases site <;> rfl
  simp only [CallSite.fieldTrace, CallSite.enterTrace, leafTrace, List.length_append, List.length_singleton,
    Crypto.P256.PointLoad.X86_64.parent_trace_length, size, leaf_length]

end Discv5.Imported.Secp256k1LiftX.X86_64
