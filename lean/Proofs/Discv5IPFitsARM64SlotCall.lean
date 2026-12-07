import Proofs.Discv5IPFitsARM64Callee
import Proofs.Discv5IPFitsARM64SlotGate

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

def matchesPrefix (s : State) (i : Nat) : Bool :=
  Discv5.Reference.prefixEqual (slot s i).endpoint.byte (candidate s).byte ((policy s).prefix (candidate s)) == 1

def CheckedPrefix := Discv5.Requirements.PrefixEqual.ARM64.Expected

def slotPrefixTrace (s : State) (i : Nat) : List Access :=
  [event s.pc 38, event s.pc 39, event s.pc 40, event s.pc 41] ++
    PrefixCall.publicEvents (prefixTarget s.pc) (slotBase s i + 0x58) (candidateBase s + 16)
      ((policy s).prefix (candidate s)) ++ [event s.pc 42]

noncomputable def slotLANTrace (s : State) (i : Nat) : List Access :=
  [event s.pc 45, event s.pc 46] ++
    LANCall.publicEvents ⟨lanTarget s.pc, slotBase s i + 0x48,
      (slot s i).endpoint.family, (slot s i).endpoint.address, (stack s).base, sitePC s.pc 47⟩

theorem slot_prefix_check {initial s : State} (callee : CheckedPrefix) (entry : Entry initial)
    (cursor : Cursor initial 38 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial (if matchesPrefix initial i then 43 else 53) t ∧ LoopArgs initial t i counts ∧
      trace.length ≤ 150 ∧ TraceGranted initial trace ∧ trace = slotPrefixTrace initial i := by
  obtain ⟨left, c39⟩ := cursor.addAt (j := 39) entry 0 22 0x58 rfl (by decide) rfl rfl
  let a := writeAt s 0 (s.readReg64 (.gpr 22) + 0x58#64) (sitePC initial.pc 39)
  obtain ⟨right, c40⟩ := c39.addAt (j := 40) entry 1 19 16 rfl (by decide) rfl rfl
  let b := writeAt a 1 (a.readReg64 (.gpr 19) + 16#64) (sitePC initial.pc 40)
  obtain ⟨bits, c41⟩ := c40.moveAt (j := 41) entry 2 26 rfl (by decide) rfl rfl
  let c := writeAt b 2 (b.readReg64 (.gpr 26)) (sitePC initial.pc 41)
  have aLeft : c.readReg64 .x0 = slotBase initial i + 0x58 := by
    change s.readReg64 (.gpr 22) + 0x58#64 = _
    rw [args.pointer]
    rfl
  have aRight : c.readReg64 .x1 = candidateBase initial + 16 := by
    change s.readReg64 (.gpr 19) + 16#64 = _
    rw [args.args.candidate]
    rfl
  have nBits : (c.readReg64 .x2).toNat = (policy initial).prefix (candidate initial) := args.bits
  have loan := slot_prefix_loan entry c41 listed aLeft aRight nBits
  obtain ⟨v, trace, run, c42, reference, high, length, safety⟩ :=
    PrefixCall.run callee entry c41 (prefix_code_valid entry) loan
  have out := reference.trans (slot_prefix_expected entry c41 listed aLeft aRight nBits)
  have zero : (v.readReg .W64 .x0 == 0#64) = !(matchesPrefix initial i) := by
    change (v.readReg64 .x0 == 0#64) = _
    rw [out]
    unfold matchesPrefix Discv5.Reference.prefixEqual
    split <;> decide
  have target : BitVec.ofNat 64 (4 * (42 : Site).val) + (if !(matchesPrefix initial i) then 44#64 else 4#64) =
      BitVec.ofNat 64 (4 * (if matchesPrefix initial i then (43 : Site) else 53).val) := by
    cases matchesPrefix initial i <;> rfl
  obtain ⟨branch, next⟩ := c42.cbzAt entry .W64 0 44 (!(matchesPrefix initial i)) rfl zero target
  have aArgs : LoopArgs initial a i counts := args.scratch 0 _ _ (by decide)
  have bArgs : LoopArgs initial b i counts := aArgs.scratch 1 _ _ (by decide)
  have cArgs : LoopArgs initial c i counts := bArgs.scratch 2 _ _ (by decide)
  refine ⟨_, _, left.append (right.append (bits.append (run.append branch))), next,
    cArgs.keep (fun r lo hi => high r (by omega) (by intro eq; subst r; contradiction)), ?_,
    (TraceGranted.plain entry 38).append ((TraceGranted.plain entry 39).append
      ((TraceGranted.plain entry 40).append
        ((PrefixCall.trace_granted entry c41 listed aLeft aRight nBits safety).append (TraceGranted.plain entry 42)))), ?_⟩
  have childBits : Discv5.Requirements.PrefixEqual.ARM64.bits (enterCall initial c .subnetPrefix) =
      (policy initial).prefix (candidate initial) :=
    (congrArg BitVec.toNat (write_other _ _ _ _ _ (by decide))).trans nBits
  · let n := Discv5.Requirements.PrefixEqual.ARM64.bits (enterCall initial c .subnetPrefix)
    change trace.length = 1 + (8 * (n / 8) + 7 + if n % 8 = 0 then 0 else 7) at length
    have nEq : n = (policy initial).prefix (candidate initial) := childBits
    rw [nEq] at length
    have fits := entry.prefixFits
    change ((policy initial).prefix (candidate initial)) ≤ 128 at fits
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
    split at length <;> omega
  · obtain ⟨_, traceEq, _, _, viewEq⟩ := safety
    let child := enterCall initial c .subnetPrefix
    have l : Discv5.Requirements.PrefixEqual.ARM64.left child = slotBase initial i + 0x58 :=
      (write_other _ _ _ _ _ (by decide)).trans aLeft
    have r : Discv5.Requirements.PrefixEqual.ARM64.right child = candidateBase initial + 16 :=
      (write_other _ _ _ _ _ (by decide)).trans aRight
    have n : Discv5.Requirements.PrefixEqual.ARM64.bits child = (policy initial).prefix (candidate initial) :=
      (congrArg BitVec.toNat (write_other _ _ _ _ _ (by decide))).trans nBits
    have pc : child.pc = prefixTarget initial.pc := rfl
    change _ = PrefixCall.publicEvents child.pc (Discv5.Requirements.PrefixEqual.ARM64.left child)
      (Discv5.Requirements.PrefixEqual.ARM64.right child) (Discv5.Requirements.PrefixEqual.ARM64.bits child) at viewEq
    simp [slotPrefixTrace, traceEq, viewEq, pc, l, r, n, event]

theorem slot_endpoint_spilled {s : State} (entry : Entry s) {i : Nat} (listed : i < slots) :
    endpoint (spilled s) (slotBase s i + 0x48) = (slot s i).endpoint := by
  have read (off : Nat) (fits : off + 8 ≤ stride) :
      (spilled s).read64 (slotBase s i + BitVec.ofNat 64 off) = s.mem.read64 (slotBase s i + BitVec.ofNat 64 off) :=
    read64_same _ (slot_footprint entry listed fits)
  have family := read 80 (by decide)
  have first := read 88 (by decide)
  have last := read 96 (by decide)
  let p := slotBase s i
  change (⟨(spilled s).read64 (p + 0x48 + 8),
      ⟨(spilled s).read64 (p + 0x48 + 16), (spilled s).read64 (p + 0x48 + 24)⟩⟩ : Endpoint) =
    ⟨s.mem.read64 (p + 0x48 + 8),
      ⟨s.mem.read64 (p + 0x48 + 16), s.mem.read64 (p + 0x48 + 24)⟩⟩
  simp only [BitVec.add_assoc]
  change (⟨(spilled s).read64 (slotBase s i + 80#64),
      ⟨(spilled s).read64 (slotBase s i + 88#64), (spilled s).read64 (slotBase s i + 96#64)⟩⟩ : Endpoint) =
    ⟨s.mem.read64 (slotBase s i + 80#64),
      ⟨s.mem.read64 (slotBase s i + 88#64), s.mem.read64 (slotBase s i + 96#64)⟩⟩
  rw [family, first, last]

theorem slot_endpoint_valid {s : State} (entry : Entry s) {i : Nat} (listed : i < slots) :
    (Region.mk (slotBase s i + 0x48) 32).Valid := by
  have valid := (loan_valid entry).2.2.2
  change (tableBase s).toNat + slots * stride ≤ 2^64 at valid
  have range := slot_offset_fits listed (off := 72) (width := 32) (by decide)
  change (slotBase s i + BitVec.ofNat 64 72).toNat + 32 ≤ 2^64
  rw [slot_address_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i * stride + 72 < 2^64 by omega),
    Nat.mod_eq_of_lt (show (tableBase s).toNat + (i * stride + 72) < 2^64 by omega)]
  omega

theorem slot_lan_call {initial s : State} (callee : LANCall.Checked) (entry : Entry initial)
    (cursor : Cursor initial 45 s) {i : Nat} {counts : Counts}
    (listed : i < slots) (args : LoopArgs initial s i counts) (family : (slot initial i).endpoint.family = (candidate initial).family) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧ Cursor initial 47 t ∧
      LoopArgs initial t i counts ∧ (t.readReg64 .x0 != 0) = (slot initial i).endpoint.isLAN ∧ trace.length ≤ 35 ∧ TraceGranted initial trace ∧ trace = slotLANTrace initial i := by
  let p := slotBase initial i + 0x48#64
  obtain ⟨setup, c46⟩ := cursor.addAt (j := 46) entry 0 22 0x48 rfl (by decide) rfl rfl
  let v := writeAt s 0 (s.readReg64 (.gpr 22) + 0x48#64) (sitePC initial.pc 46)
  have pArg : v.readReg64 .x0 = p := by
    change (writeAt s 0 _ _).readReg64 (.gpr 0) = p
    rw [write_same s 0 _ _ (by decide), args.pointer]
  have pRead : (spilled initial).canRead (p + 8) 24 = true := by
    change (spilled initial).canRead (slotBase initial i + 0x48#64 + 8#64) 24 = true
    rw [BitVec.add_assoc]
    exact slot_read entry listed (off := 80) (width := 24) (by decide)
  have equal := slot_endpoint_spilled entry listed
  have sameFamily : (spilled initial).read64 (p + 8) = (candidate initial).family :=
    (congrArg Endpoint.family equal).trans family
  have validFamily : (spilled initial).read64 (p + 8) = 4 ∨ (spilled initial).read64 (p + 8) = 6 :=
    sameFamily.symm ▸ entry.candidateFamily
  have loan := LANCall.enter entry .slotLAN rfl c46 p pArg (slot_endpoint_valid entry listed) pRead validFamily
  obtain ⟨t, trace, native, at47, reference, kept, length, safety⟩ :=
    LANCall.run callee entry .slotLAN rfl c46 loan
  have epReg : (enterCall initial v .slotLAN).readReg64 .x0 = p :=
    (write_other _ _ _ _ _ (by decide)).trans pArg
  have mem : (enterCall initial v .slotLAN).mem = spilled initial := c46.mem
  have raw : t.readReg64 .x0 =
      IPLAN.reference (IPLAN.ARM64.family (enterCall initial v .slotLAN))
        (IPLAN.ARM64.address (enterCall initial v .slotLAN)) := reference
  have projected : t.readReg64 .x0 =
      IPLAN.reference (slot initial i).endpoint.family (slot initial i).endpoint.address := by
    rw [raw]
    unfold IPLAN.ARM64.family IPLAN.ARM64.address IPLAN.ARM64.endpoint
    rw [mem, epReg]
    exact congrArg (fun e : Endpoint => IPLAN.reference e.family e.address) equal
  have code : (t.readReg64 .x0 != 0) = (slot initial i).endpoint.isLAN := by
    rw [projected]
    unfold Endpoint.isLAN IPLAN.reference
    split <;> split <;> decide
  have vArgs : LoopArgs initial v i counts := args.scratch 0 _ _ (by decide)
  refine ⟨t, _, setup.append native, at47, vArgs.keep (fun r lo hi => kept r lo (by intro eq; subst r; contradiction)),
    code, ?_, (TraceGranted.plain entry 45).append (LANCall.slot_trace_granted entry c46 listed pArg safety), ?_⟩
  · simp only [List.cons_append, List.nil_append, List.length_cons]
    omega
  · obtain ⟨_, traceEq, _, viewEq⟩ := safety
    let child := enterCall initial v .slotLAN
    have stackEq : child.sp = (stack initial).base := c46.sp
    have link : IPLAN.ARM64.link child = sitePC initial.pc 47 := write_same _ _ _ _ (by decide)
    have pc : child.pc = lanTarget initial.pc := rfl
    have view : LANCall.publicCall child =
        ⟨lanTarget initial.pc, p, (slot initial i).endpoint.family, (slot initial i).endpoint.address,
          (stack initial).base, sitePC initial.pc 47⟩ := by
      unfold LANCall.publicCall IPLAN.ARM64.family IPLAN.ARM64.address
      change IPLAN.ARM64.endpoint child = p at epReg
      change child.mem = spilled initial at mem
      rw [pc, epReg, mem, stackEq, link]
      exact congrArg (fun e : Endpoint => LANCall.PublicCall.mk (lanTarget initial.pc) p e.family e.address
        (stack initial).base (sitePC initial.pc 47)) equal
    change _ = LANCall.publicEvents (LANCall.publicCall child) at viewEq
    simp [slotLANTrace, traceEq, viewEq, view, event, p, CallSite.site]

end Discv5.IPFits.ARM64
