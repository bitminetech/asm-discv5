import ImportedProofs.Secp256k1LiftX.RISCV64.NativeReturn
import Proofs.P256ModMul.RISCVTrace
import Proofs.P256ModPow.RISCVPublicCall

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64
  (observations observations_append public_fragment projectAll execute observations_lift)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2 = b.reg 2
  output : a.reg 10 = b.reg 10
  input : a.reg 11 = b.reg 11
  link : a.reg 1 = b.reg 1
  tag : tagInput a = tagInput b
  coordinate : coordinateInput a = coordinateInput b

theorem fragment_trace {code : List Crypto.X25519.Invert.RISCV64.Op} {known : List Reg} {s t : CPU}
    (same : PublicFlow known s t)
    (cert : ((projectAll code).bind fun ops => publicPath ops known).isSome = true) :
    observations code s = observations code t := by
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp cert
  exact (public_fragment same checked).1

private theorem call_setup_cert (site : CallSite) :
    ((projectAll site.prepare).bind fun ops => publicPath ops [0, 2, 9, 27]).isSome = true := by
  cases site <;> decide +kernel

theorem CallSite.public_setup (site : CallSite) {s t : CPU}
    (same : PublicFlow [0, 2, 9, 27] s t) : observations site.code s = observations site.code t := by
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp (call_setup_cert site)
  have shared := public_fragment same checked
  rw [CallSite.code, observations_append, observations_append, shared.1]
  change _ ++ [[Access.fetch (execute site.prepare s).pc 4]] =
    _ ++ [[Access.fetch (execute site.prepare t).pc 4]]
  rw [shared.2.pc]

set_option linter.unusedSimpArgs false in
theorem CallSite.public_callee (site : CallSite) {base : Addr} {s t : CPU}
    (ps : s.pc = base + BitVec.ofNat 64 site.startOffset)
    (pt : t.pc = base + BitVec.ofNat 64 site.startOffset)
    (sp : s.reg 2 = t.reg 2) (out : s.reg 9 = t.reg 9) (pool : s.reg 27 = t.reg 27) :
    PublicFlow [1, 2, 10, 11, 12, 13] (site.entered s) (site.entered t) := by
  have e : EnteredChild site base s (site.entered s) := site.enters ps
  have f : EnteredChild site base t (site.entered t) := site.enters pt
  have eq : site.pointers s = site.pointers t := by
    have sp' : s.reg 2#5 = t.reg 2#5 := sp
    have out' : s.reg 9#5 = t.reg 9#5 := out
    have pool' : s.reg 27#5 = t.reg 27#5 := pool
    cases site <;> simp [CallSite.pointers, sp', out', pool', ps.trans pt.symm]
  refine ⟨e.pc.trans f.pc.symm, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e.link, f.link]
  · rw [e.stack, f.stack, sp]
  · rw [e.destination, f.destination, eq]
  · rw [e.left, f.left, eq]
  · rw [e.right, f.right, eq]
  · rw [e.modulus, f.modulus, pool]

set_option maxRecDepth 30000 in
private theorem simple_field_cert (op : FieldOp) (leaf : op ≠ .mul) :
    ((projectAll (nativeFieldCode op)).bind fun ops =>
      publicPath ops [1, 2, 10, 11, 12, 13]).isSome = true := by
  cases op
  · contradiction
  all_goals decide +kernel

set_option maxRecDepth 30000 in
theorem public_field (op : FieldOp) {s t : CPU}
    (same : PublicFlow [1, 2, 10, 11, 12, 13] s t) :
    observations (nativeFieldCode op) s = observations (nativeFieldCode op) t := by
  by_cases mul : op = .mul
  · subst op
    change observations (Crypto.P256.ModMul.RISCV64.program.map Crypto.X25519.Invert.RISCV64.lift) s =
      observations (Crypto.P256.ModMul.RISCV64.program.map Crypto.X25519.Invert.RISCV64.lift) t
    rw [observations_lift, observations_lift]
    exact Crypto.P256.ModMul.RISCV64.public_trace same
  · exact fragment_trace same (simple_field_cert op mul)

theorem CallSite.public_field_events (site : CallSite) (op : FieldOp) {base : Addr} {s t : CPU}
    (ps : s.pc = base + BitVec.ofNat 64 site.startOffset)
    (pt : t.pc = base + BitVec.ofNat 64 site.startOffset)
    (sp : s.reg 2 = t.reg 2) (out : s.reg 9 = t.reg 9) (pool : s.reg 27 = t.reg 27) :
    site.fieldEvents op s = site.fieldEvents op t := by
  have same : PublicFlow [0, 2, 9, 27] s t := by
    refine ⟨ps.trans pt.symm, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact sp
    · exact out
    · exact pool
  unfold CallSite.fieldEvents
  rw [site.public_setup same, public_field op (site.public_callee ps pt sp out pool)]

theorem WorkingState.public_addresses {a b s t : CPU} {es et : List (List Access)}
    (same : SamePublic a b) (wa : WorkingState a s es) (wb : WorkingState b t et)
    (pc : s.pc = t.pc) : PublicFlow [0, 2, 9, 27] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · rw [wa.stack, wb.stack, same.stack]
  · rw [wa.output, wb.output, same.output]
  · rw [wa.pool, wb.pool, same.pc]

open Crypto.P256.ModPow.RISCV64 (Invocation initialExponent)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

attribute [local irreducible] computedRadicand

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem exponent_value {s : CPU} (c : EntryResources s) (k : Constants s)
    (r : RadicandReady s) :
    initialExponent (r.power_resources c k).invocation.cpu = (prime + 1) / 4 := by
  let before := computedRadicand s
  let entered := CallSite.candidate.entered before
  have call : EnteredChild .candidate s.pc before entered := CallSite.candidate.enters r.pc
  have geom : PowerGeometry s entered := power_geometry r.pc r.state.stack r.state.pool
  have address : entered.reg 12 = (exponentRecord s).base := congrArg Crypto.Baseline.Region.base geom.exponent
  change (readLimbs entered.mem (entered.reg 12)).value = _
  rw [address, call.memory]
  have bytes := r.state.image_limbs c 0x11d8 (by change 0x11d8 + 32 ≤ 0x11f8; decide)
  exact (congrArg Words.value bytes).trans k.exponent

private theorem invocation_cast {a b : Addr} (h : a = b) (i : Invocation b) :
    let adjusted : Invocation a := h.symm ▸ i
    adjusted.cpu = i.cpu ∧ adjusted.trace = i.trace := by
  cases h
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem power_public {a b : CPU} (ca : EntryResources a) (cb : EntryResources b)
    (ka : Constants a) (kb : Constants b) (ra : RadicandReady a) (rb : RadicandReady b)
    (same : SamePublic a b) :
    (observations CallSite.candidate.code (computedRadicand a) ++ (ra.power_resources ca ka).invocation.trace) =
      (observations CallSite.candidate.code (computedRadicand b) ++ (rb.power_resources cb kb).invocation.trace) := by
  let ia := (ra.power_resources ca ka).invocation
  let ib := (rb.power_resources cb kb).invocation
  have base := congrArg powBase same.pc
  let adjusted : Invocation (powBase a.pc) := base.symm ▸ ib
  obtain ⟨cpu, trace⟩ : adjusted.cpu = ib.cpu ∧ adjusted.trace = ib.trace := invocation_cast base ib
  have p : (computedRadicand a).pc = (computedRadicand b).pc := by rw [ra.pc, rb.pc, same.pc]
  have addresses := ra.state.public_addresses same rb.state p
  have ps := ra.pc
  have pt : (computedRadicand b).pc = a.pc + BitVec.ofNat 64 CallSite.candidate.startOffset := by
    rw [rb.pc, same.pc]
  have child := CallSite.candidate.public_callee ps pt
    (addresses.regs 2 (by decide)) (addresses.regs 9 (by decide)) (addresses.regs 27 (by decide))
  have left : EnteredChild .candidate a.pc (computedRadicand a) (CallSite.candidate.entered (computedRadicand a)) :=
    CallSite.candidate.enters ps
  have right : EnteredChild .candidate a.pc (computedRadicand b) (CallSite.candidate.entered (computedRadicand b)) :=
    CallSite.candidate.enters pt
  have arg : PublicFlow Crypto.P256.ModPow.RISCV64.entryPublic ia.cpu adjusted.cpu := by
    refine ⟨child.pc.trans (congrArg CPU.pc cpu).symm, ?_⟩
    intro r h
    rw [cpu]
    change (CallSite.candidate.entered (computedRadicand a)).reg r =
      (CallSite.candidate.entered (computedRadicand b)).reg r
    have zero : r = 0 ∨ r ∈ ([1, 2, 10, 11, 12, 13] : List Reg) := by
      simp only [Crypto.P256.ModPow.RISCV64.entryPublic, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto
    rcases zero with rfl | held
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact child.regs r held
  have exponent : initialExponent ia.cpu = initialExponent adjusted.cpu := by
    rw [cpu]
    exact (exponent_value ca ka ra).trans (exponent_value cb kb rb).symm
  have link : ia.cpu.reg 1 = adjusted.cpu.reg 1 := by
    rw [cpu]
    exact left.link.trans right.link.symm
  exact congrArg₂ List.append (CallSite.candidate.public_setup addresses)
    ((Invocation.public_trace ⟨arg, exponent, link⟩).trans trace)

end Discv5.Imported.Secp256k1LiftX.RISCV64
