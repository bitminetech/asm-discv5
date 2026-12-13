import ImportedProofs.Secp256k1Verify.X86_64.CallView

namespace Discv5.Imported.Secp256k1Verify.X86_64
open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlice_subset)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement read_word_of_agreement)
open Secp256k1PointDouble (Valid prime)
open Secp256k1PointAdd (affine Adds)
open Secp256k1PointAdd.X86_64 (pointAt ValueAt)
open Secp256k1PointMul.X86_64 (Reduced)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

structure FieldConstants (s : Cpu) : Prop where
  modulus : (readLimbs s.mem (s.rip + 0x17c8#64)).value = prime
  inverse : s.mem.readSize .q (s.rip + 0x17e8#64) = 0xd838091dd2253531
  one : (readLimbs s.mem (s.rip + 0x17f0#64)).value = 0x1000003d1
  tripleB : (readLimbs s.mem (s.rip + 0x18d8#64)).value = 0x1500005025
  exponent : (readLimbs s.mem (s.rip + 0x1918#64)).value = Secp256k1PointAffine.inverseExponent

structure FieldPlaced (base : Val) (c : Cpu) : Prop where
  modulus : (readLimbs c.mem (base + 0x17c8#64)).value = prime
  inverse : c.mem.readSize .q (base + 0x17e8#64) = 0xd838091dd2253531
  one : (readLimbs c.mem (base + 0x17f0#64)).value = 0x1000003d1
  tripleB : (readLimbs c.mem (base + 0x18d8#64)).value = 0x1500005025
  exponent : (readLimbs c.mem (base + 0x1918#64)).value = Secp256k1PointAffine.inverseExponent

theorem Entry.called_field {s u : Cpu} {a : Authority} {site : Site} (h : Entry s a)
    (view : CallView s u site) (state : ScalarState s u) (field : FieldConstants s) :
    FieldPlaced s.rip (site.calledState u) := by
  let c := site.calledState u
  have limbs (off : Nat) (fit : off + 32 ≤ (linked s).bytes) :
      readLimbs c.mem (s.rip + BitVec.ofNat 64 off) = readLimbs s.mem (s.rip + BitVec.ofNat 64 off) :=
    read_limbs_of_agreement s.mem c.mem (regionSlice (linked s) off 32) (regionSlice_valid _ _ _ h.image.extent fit)
      (by decide : 32 ≤ 32) (fun p hit => h.call_image view state p (regionSlice_inside _ _ _ h.image.extent fit p hit))
  have word := read_word_of_agreement s.mem c.mem (linked s) h.image.extent (h.call_image view state) 0x17e8
    (by change _ ≤ 0x1998; decide)
  exact ⟨(congrArg Crypto.P256.ModAdd.Words.value (limbs 0x17c8 (by change _ ≤ 0x1998; decide))).trans field.modulus,
    word.trans field.inverse,
    (congrArg Crypto.P256.ModAdd.Words.value (limbs 0x17f0 (by change _ ≤ 0x1998; decide))).trans field.one,
    (congrArg Crypto.P256.ModAdd.Words.value (limbs 0x18d8 (by change _ ≤ 0x1998; decide))).trans field.tripleB,
    (congrArg Crypto.P256.ModAdd.Words.value (limbs 0x1918 (by change _ ≤ 0x1998; decide))).trans field.exponent⟩

structure LocalPoint (s t : Cpu) (off : Nat) : Prop where
  reduced : Reduced t.mem (pointSlot s off 96).base
  valid : Valid (pointAt t.mem (pointSlot s off 96).base)

structure LocalPointProduct (s u t : Cpu) (site : Site) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset + 5)
  state : ScalarState s t
  output : LocalPoint s t site.destination
  value : affine (pointAt t.mem (pointSlot s site.destination 96).base) =
    Secp256k1PointMul.scalarMul (affine (pointAt u.mem (pointSlot s site.other 96).base))
      (localWord s u site.operand)
  frame : ∀ p, ¬ (callWork s).Contains p → ¬ (pointSlot s site.destination 96).Contains p →
    t.mem.read p = u.mem.read p

attribute [local irreducible] Site.calledState Site.preparedState

structure PointCallAt (s u : Cpu) (site : Site) : Prop where
  pc : u.rip = s.rip + BitVec.ofNat 64 site.argumentOffset
  sp : u.regs.get .rsp = s.regs.get .rsp - 888#64
  live : u.ms = none

def PointMulTrace (s u : Cpu) (site : Site) (events : List Event) : Prop :=
  PointCallAt s u site ∧
    ∃ (inv : Secp256k1PointMul.X86_64.Invocation (scalarBase s)) (inside : List Event),
      inv.cpu = site.calledState u ∧ Secp256k1PointMul.X86_64.CallableTrace inv inside ∧
        events = site.trace u ++ inside

theorem Entry.point_mul_local {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (site : Site) (kind : site.child = .scalar) (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 site.argumentOffset)
    (state : ScalarState s u) (align : s.rip.toNat % 8 = 0)
    (constants : FieldConstants s) (point : LocalPoint s u site.other) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ LocalPointProduct s u t site ∧
      events.length = 4 + Secp256k1PointMul.X86_64.instructionCount ∧ PointMulTrace s u site events := by
  let c := site.calledState u
  have view := h.call_view site past pc state
  have g := site.point_mul_regions kind state.stack view.ready view.sp view.registers
  have fields := h.called_field view state constants
  have modAddr : (Secp256k1PointMul.X86_64.modulus (scalarBase s)).base = s.rip + 0x17c8#64 := by
    unfold Secp256k1PointMul.X86_64.modulus scalarBase
    change s.rip + 0x6c0#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have b3Addr : (Secp256k1PointMul.X86_64.b3 (scalarBase s)).base = s.rip + 0x18d8#64 := by
    unfold Secp256k1PointMul.X86_64.b3 Secp256k1PointAdd.X86_64.b3 Secp256k1PointMul.X86_64.addBase scalarBase
    change s.rip + 0x6c0#64 + _ + _ = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have sourceFit : site.other + 96 ≤ 888 := by cases site <;> first | decide | contradiction
  have before := h.called_point view site.other sourceFit
  have values : ScalarPointValues (scalarBase s) c := by
    constructor
    · rw [modAddr]
      exact (value_at _ _).trans fields.modulus
    · rw [modAddr, BitVec.add_assoc]
      exact fields.inverse
    · rw [modAddr, BitVec.add_assoc]
      exact (value_at _ _).trans fields.one
    · rw [b3Addr]
      exact (value_at _ _).trans fields.tripleB
    · rw [g.point]
      exact before.2.mpr point.reduced
    · rw [g.point]
      change Valid (pointAt (site.calledState u).mem (pointSlot s site.other 96).base)
      rw [before.1]
      exact point.valid
  obtain ⟨t, events, run, next, sp, count, inv, inside, cpu, result, traced, traceEq⟩ :=
    h.point_mul_child site kind past pc state.live state.stack align values
  have returned := result.returned
  have writable := result.frame
  have reduced := result.reduced
  have valid := result.output
  have value := result.scalarMul
  rw [cpu] at returned writable reduced valid value
  rw [g.result] at reduced valid value
  have destFit : 920 + site.destination + 96 ≤ (stack s).bytes := by change _ ≤ 1808; cases site <;> decide
  have workFit : 0 + 920 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have stackIn := regionSlice_subset _ 0 912 0 920 h.stackRead.extent (by decide) (by decide) workFit
  have callIn := regionSlice_subset _ 912 8 0 920 h.stackRead.extent (by decide) (by decide) workFit
  have kept (p : Val) (awayWork : ¬ (callWork s).Contains p)
      (awayDest : ¬ (pointSlot s site.destination 96).Contains p) : t.mem.read p = u.mem.read p :=
    (writable p (by rw [g.stack]; exact fun j => awayWork (stackIn p j))
      (by rwa [g.result])).trans (view.cells p (fun j => awayWork (callIn p j)))
  have image (p : Val) (hit : (linked s).Contains p) : t.mem.read p = u.mem.read p :=
    kept p (fun w => h.stackCode p ⟨regionSlice_inside _ _ _ h.stackRead.extent workFit p w,hit⟩)
      (fun w => h.stackCode p ⟨regionSlice_inside _ _ _ h.stackRead.extent destFit p w,hit⟩)
  refine ⟨t, events, run, ⟨next, h.restore_scalar_state view state sp returned.live returned.saved image,
    ⟨reduced, valid⟩, ?_, kept⟩, count,⟨⟨pc,state.stack,state.live⟩,inv,inside,cpu,traced,traceEq⟩⟩
  have scalarFit : site.operand + 32 ≤ 888 := by cases site <;> decide
  unfold Secp256k1PointMul.X86_64.scalarAt at value
  rw [g.point, g.scalar] at value
  change _ = Secp256k1PointMul.scalarMul
    (affine (pointAt (site.calledState u).mem (pointSlot s site.other 96).base))
    (ValueAt (site.calledState u).mem (pointSlot s site.operand 32).base) at value
  rw [before.1] at value
  rw [value_at] at value
  change _ = Secp256k1PointMul.scalarMul _ (localWord s c site.operand) at value
  rw [h.called_slice view site.operand scalarFit] at value
  exact value

end Discv5.Imported.Secp256k1Verify.X86_64
