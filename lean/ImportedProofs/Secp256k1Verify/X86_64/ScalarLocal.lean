import ImportedProofs.Secp256k1Verify.X86_64.MulReplay
import ImportedProofs.Secp256k1Verify.X86_64.PointGeometry
import ImportedProofs.Secp256k1Verify.X86_64.Constants

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlice_subset regionSlices_disjoint
  disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase store64_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModMul.X86_64 (readLimbs scratchRegion linkRegion tableRegion resultRegion leftRegion rightRegion pushed_byte)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement read_word_of_agreement written_limbs written_outside)
open Crypto.P256.PointLoad.X86_64 (fieldRead)
open Crypto.P256.ModMul (Modulus)

set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

def localWord (s u : Cpu) (offset : Nat) : Nat := (readLimbs u.mem (pointSlot s offset 32).base).value

def orderRegion (s : Cpu) : Region := regionSlice (linked s) 0x1830 72

structure ScalarState (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp - 888#64
  live : u.ms = none
  output : u.regs.get .rbx = s.regs.get .rcx
  orderPtr : u.regs.get .r15 = s.rip + 0x1830#64
  stable : ∀ p, (linked s).Contains p → u.mem.read p = s.mem.read p
  verdict : u.regs.get .rbp = 0#64

structure LocalResult (s u t : Cpu) (site : Site) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset + 5)
  state : ScalarState s t
  value : localWord s t site.destination =
    Crypto.P256.ModMul.referenceValue order (localWord s u site.operand) (localWord s u site.other)
  frame : ∀ p, ¬ (regionSlice (stack s) 864 56).Contains p → ¬ (pointSlot s site.destination 32).Contains p →
    t.mem.read p = u.mem.read p

private theorem field_read_limbs (s : Cpu) (r : GPR) :
    fieldRead s r = readLimbs s.mem (s.regs.get r) := by
  simp only [fieldRead, Crypto.P256.ModAdd.X86_64.readLimbs, readLimbs, Crypto.X86_64.byteView_read64]

attribute [local irreducible] Site.calledState Site.preparedState Site.mulAfter

theorem Entry.modular_local {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (curve : CurveConstants s) (site : Site) (mul : site.child = .mul)
    (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 site.argumentOffset) (state : ScalarState s u)
    (rightBound : localWord s u site.other < order) :
    LinkedReplay (fullFamily s.rip) a u (site.mulTrace u) (site.mulAfter u) ∧
      LocalResult s u (site.mulAfter u) site ∧ Crypto.P256.ModMul.X86_64.InputValues (site.calledState u) := by
  let called := site.calledState u
  let out := site.mulAfter u
  let root := h.executable .verify
  obtain ⟨_, ready, _, regs, mem, _⟩ :=
    h.linked_child_entry site pc state.live state.stack (past.keeps_code root (h.code .verify))
  have g := site.mul_regions mul state.stack state.orderPtr ready regs
  have callSP : called.regs.get .rsp = u.regs.get .rsp - 8#64 := by
    rw [show called.regs = _ from regs, Regs.get_set_same]
  have keepReg (r : GPR) (sp : r ≠ .rsp) (d : r ≠ .rdi) (l : r ≠ .rsi)
      (rt : r ≠ .rdx) (cfg : r ≠ .rcx) : called.regs.get r = u.regs.get r := by
    rw [show called.regs = _ from regs, Regs.get_set_ne _ _ _ _ sp.symm]
    exact ready.saved r d l rt cfg
  let frame := regionSlice (stack s) 864 56
  have fit : 864 + 56 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have frameValid := regionSlice_valid _ _ _ h.stackRead.extent fit
  have linkValid := regionSlice_valid (stack s) 912 8 h.stackRead.extent (by change _ ≤ 1808; decide)
  have linkIn := regionSlice_subset (stack s) 912 8 864 56 h.stackRead.extent (by decide) (by decide) fit
  have callFrame (p : Val) (away : ¬frame.Contains p) : called.mem.read p = u.mem.read p := by
    have l : (linkRegion called).base = u.regs.get .rsp - 8#64 := callSP
    rw [show called.mem = _ from mem]
    apply store64_outside
    rw [← l, g.link]
    exact caller_outside_delta _ linkValid p (fun hit => away (linkIn p hit))
  have base (register : GPR) (slot : Region) (eq : called.regs.get register = slot.base)
      (valid : slot.Valid) (width : 32 ≤ slot.bytes) (apart : frame.Disjoint slot) :
      fieldRead called register = readLimbs u.mem slot.base := by
    rw [field_read_limbs, eq]
    exact read_limbs_of_agreement _ _ _ valid width (fun p hit => callFrame p (fun dst => apart p ⟨dst,hit⟩))
  have slotFit (off : Nat) (which : off = site.operand ∨ off = site.other ∨ off = site.destination) :
      920 + off + 32 ≤ (stack s).bytes := by
    rcases which with rfl | rfl | rfl <;> change _ ≤ 1808 <;> cases site <;> decide
  have slotValid (off : Nat) (fits : 920 + off + 32 ≤ (stack s).bytes) : (pointSlot s off 32).Valid :=
    regionSlice_valid _ _ _ h.stackRead.extent fits
  have slotApart (off : Nat) (fits : 920 + off + 32 ≤ (stack s).bytes) : frame.Disjoint (pointSlot s off 32) :=
    regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by omega : 864 + 56 ≤ 920 + off) fits
  have left := base .rsi (pointSlot s site.operand 32) (congrArg Region.base g.left)
    (slotValid _ (slotFit _ (.inl rfl))) (by change 32 ≤ 32; decide) (slotApart _ (slotFit _ (.inl rfl)))
  have right := base .rdx (pointSlot s site.other 32) (congrArg Region.base g.right)
    (slotValid _ (slotFit _ (.inr (.inl rfl)))) (by change 32 ≤ 32; decide) (slotApart _ (slotFit _ (.inr (.inl rfl))))
  have tableFit : 0x1830 + 72 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
  have tableValid : (orderRegion s).Valid := regionSlice_valid _ _ _ h.image.extent tableFit
  have tableIn := regionSlice_inside (linked s) 0x1830 72 h.image.extent tableFit
  have frameIn := regionSlice_inside (stack s) 864 56 h.stackRead.extent fit
  have tableAway := disjoint_subsets h.stackCode frameIn tableIn
  have tablePtr : called.regs.get .rcx = (orderRegion s).base := congrArg Region.base g.table
  have unchanged (p : Val) (hit : (orderRegion s).Contains p) : called.mem.read p = s.mem.read p :=
    (callFrame p (fun onStack => tableAway p ⟨onStack,hit⟩)).trans (state.stable p (tableIn p hit))
  have modulusEq : (fieldRead called .rcx).value = order := by
    rw [field_read_limbs, tablePtr, read_limbs_of_agreement _ _ _ tableValid (by decide : 32 ≤ 72) unchanged]
    exact curve.orderValue
  have inverseEq : (called.mem.readSize .q (called.regs.get .rcx + 32#64)).toNat = montgomeryWord := by
    have agrees := read_word_of_agreement s.mem called.mem (orderRegion s) tableValid unchanged 32 (by change 32 + 8 ≤ 72; decide)
    have inverseAddress : (orderRegion s).base + 32#64 = s.rip + BitVec.ofNat 64 (orderRecordOffset + 32) := by
      change s.rip + 0x1830#64 + 32#64 = s.rip + 0x1850#64
      rw [BitVec.add_assoc]
      rfl
    rw [tablePtr, agrees, inverseAddress, curve.orderInverse]
    decide
  have table : Modulus (fieldRead called .rcx).value (called.mem.readSize .q (called.regs.get .rcx + 32#64)).toNat := by
    rw [modulusEq, inverseEq]
    exact modulus_record
  have reduced : (fieldRead called .rdx).value < (fieldRead called .rcx).value := by
    rw [right, modulusEq]
    exact rightBound
  obtain ⟨words, replay, effect, nextPC, nextSP, inputs⟩ :=
    h.multiply_child site mul past pc state.live state.stack state.orderPtr table reduced
  have resultPtr : called.regs.get .rdi = (pointSlot s site.destination 32).base := congrArg Region.base g.result
  have actualWrite : Crypto.X86_64.byteView out.mem = Crypto.HMACSHA256.ARM64.writeWords
      (Crypto.X86_64.byteView (pushedMemory called 6)) (pointSlot s site.destination 32).base
      (Crypto.Kzg.FrMul.X86_64.outputWord words) 4 := by
    rw [← resultPtr]
    exact effect.memory
  have untouched (p : Val) (outsideWork : ¬ frame.Contains p)
      (outsideResult : ¬ (pointSlot s site.destination 32).Contains p) : out.mem.read p = u.mem.read p := by
    have outputFrame := written_outside _ (slotValid _ (slotFit _ (.inr (.inr rfl)))) (by change 32 ≤ 32; decide)
      words actualWrite p outsideResult
    have gap : 48 ≤ (p - savedBase called).toNat := by
      have noScratch : ¬ (scratchRegion called).Contains p := by
        rw [g.scratch]
        exact fun hit => outsideWork (regionSlice_subset _ _ _ _ _ h.stackRead.extent (by decide)
          (by decide : 864 + 48 ≤ 864 + 56) fit p hit)
      rw [← show (scratchRegion called).base = savedBase called from rfl]
      exact caller_outside_delta _ (g.scratch.symm ▸ regionSlice_valid _ _ _ h.stackRead.extent
        (by change 864 + 48 ≤ 1808; decide)) p noScratch
    exact outputFrame.trans ((pushed_byte called p gap).trans (callFrame p outsideWork))
  refine ⟨replay, ⟨nextPC, ⟨nextSP.trans state.stack, effect.live,
    effect.output.trans ((keepReg .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.output),
    effect.constants.trans ((keepReg .r15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.orderPtr),
    ?_, effect.input.trans ((keepReg .rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.verdict)⟩, ?_, untouched⟩, inputs⟩
  · intro p hit
    have resultIn := regionSlice_inside (stack s) (920 + site.destination) 32 h.stackRead.extent
      (slotFit _ (.inr (.inr rfl)))
    exact (untouched p (fun idx => h.stackCode p ⟨frameIn p idx,hit⟩)
      (fun idx => h.stackCode p ⟨resultIn p idx,hit⟩)).trans (state.stable p hit)
  · unfold localWord
    rw [written_limbs _ words actualWrite]
    have exactValue := effect.value
    change words.value = Crypto.P256.ModMul.referenceValue
      (fieldRead called .rcx).value (fieldRead called .rsi).value (fieldRead called .rdx).value at exactValue
    rw [modulusEq, left, right] at exactValue
    exact exactValue

end Discv5.Imported.Secp256k1Verify.X86_64
