import ImportedProofs.Secp256k1PointMul.X86_64.InitializeCode
import Proofs.P256ModPow.X86Seed

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X25519.Invert.X86_64 (copy_prefix)
open Crypto.P256.ModPow.X86_64
  (copy_control copy_grants copied_limbs four_writes_outside written_limbs)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModAdd (Words)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Secp256k1PointDouble (FieldElement Valid prime radixInverse montgomeryPoint montgomeryDecode)

private theorem one_decodes : montgomeryDecode 0x1000003d1 = 1 := by
  let radix := Crypto.P256.ModMul.radix
  have residue : (0x1000003d1 : Nat) = radix % prime := by decide +kernel
  have coprime : radix.gcd prime = 1 := by decide +kernel
  have bezout := Nat.gcd_eq_gcd_ab radix prime
  rw [coprime] at bezout
  have eq := congrArg (fun x : Int => (x : FieldElement)) bezout
  rw [residue, montgomeryDecode, ZMod.natCast_mod]
  simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, radixInverse, radix] using eq.symm

theorem infinity_representation : montgomeryPoint 0 0x1000003d1 0 = infinity := by
  simp [montgomeryPoint, one_decodes, infinity, show montgomeryDecode 0 = 0 by simp [montgomeryDecode]]

def coordinate (s : Cpu) (i : Fin 3) : Region :=
  regionSlice (localRegion s .accumulator) (32 * i.val) 32

theorem coord_base (s : Cpu) (i : Fin 3) :
    (coordinate s i).base = coreSP s + BitVec.ofNat 64 (32 * i.val) := by
  unfold coordinate regionSlice
  rw [local_base]
  simp [Local.offset]

theorem coord_valid {s : Cpu} (valid : (stack s).Valid) (i : Fin 3) : (coordinate s i).Valid :=
  regionSlice_valid _ _ _ (local_valid valid _) (by change 32 * i.val + 32 ≤ 96; have := i.isLt; omega)

theorem coord_inside {s : Cpu} (valid : (stack s).Valid) (i : Fin 3) (p : Val) :
    (coordinate s i).Contains p → (localRegion s .accumulator).Contains p :=
  regionSlice_inside _ _ _ (local_valid valid _) (by change 32 * i.val + 32 ≤ 96; have := i.isLt; omega) p

theorem zero_grants {base : Val} {inv : Invocation base} {s : Cpu}
    (active : s.regs.get .rsp = coreSP inv.cpu) (i : Fin 3) :
    ∀ j < 4, ∀ p, DataByte ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (32 * i.val + 8*j), 8⟩ p →
      canonical p = true ∧ inv.authority.writable p := by
  intro j bound p hit
  exact inv.stackWrite p (local_inside inv.stackValid _ p (coord_inside inv.stackValid i p
    (Secp256k1PointAdd.X86_64.window_in_region (coord_valid inv.stackValid i)
      (by change 8*j + 8 ≤ 32; omega) (by
        rw [coord_base, ← active, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hit))))

private theorem value_agrees_with_limbs (m : Mem) (p : Val) :
    ValueAt m p = (Crypto.P256.ModMul.X86_64.readLimbs m p).value := by
  change (Crypto.P256.ModAdd.X86_64.readLimbs m p).value = _
  simp only [Crypto.P256.ModAdd.X86_64.readLimbs, Crypto.P256.ModMul.X86_64.readLimbs,
    ← Crypto.X86_64.byteView_read64]

private theorem zero_value {before after : Mem} {p : Val}
    (memory : after = writes before p (fun _ => 0#64) 4) : ValueAt after p = 0 := by
  have assembled := written_limbs (m := before) (out := after) p (⟨0, 0, 0, 0⟩ : Words) (by
    rw [memory, writes_byteView]
    rfl)
  rw [value_agrees_with_limbs]
  rw [assembled]
  decide +kernel

theorem copy_from_field {base : Val} {inv : Invocation base} {s : Cpu}
    (active : s.regs.get .rsp = coreSP inv.cpu) (modPtr : s.regs.get .r15 = (modulus base).base)
    (live : s.ms = none) :
    WrapperGrants inv.authority oneCode s ∧
      (execute oneCode s).mem = writes s.mem (coordinate inv.cpu 1).base
        (fun i => s.mem.readSize .q (s.regs.get .r15 + 40#64 + BitVec.ofNat 64 (8*i))) 4 := by
  have dst : s.regs.get .rsp + BitVec.ofNat 64 32 = (coordinate inv.cpu 1).base := by
    rw [active, coord_base]
    rfl
  have grant := copy_grants (a := inv.authority) s .r15 .rsp 40 32 (fun _ => 4) (fun _ => 5) 4 live
    (by decide) (by decide) (by
      constructor <;> intro j bound
      · rw [modPtr]
        exact Secp256k1PointAdd.X86_64.Readable.window inv.modulusRead inv.modulusValid _ _
          (by change 40 + 8*j + 8 ≤ 72; omega)
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc, dst]
        exact Secp256k1PointAdd.X86_64.Writable.window
          (fun p h => inv.stackWrite p (local_inside inv.stackValid _ p (coord_inside inv.stackValid 1 p h)))
          (coord_valid inv.stackValid 1) _ _ (by change 8*j + 8 ≤ 32; omega))
  have copied := copy_prefix s .r15 .rsp 40 32 (fun _ => 4) (fun _ => 5) 4 live
    (by decide) (by decide) (by
      intro j bound k
      rw [modPtr, dst]
      apply caller_outside_delta _ (coord_valid inv.stackValid 1)
      intro hit
      have h : (modulus base).Contains ((modulus base).base + BitVec.ofNat 64 (40 + 8*j) + BitVec.ofNat 64 k.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ inv.modulusValid _ (by
          change 40 + 8*j + k.val < 72
          have := k.isLt
          omega)
      exact inv.stackModulus _ ⟨local_inside inv.stackValid _ _ (coord_inside inv.stackValid 1 _ hit), h⟩)
  refine ⟨scalar_grants ?_ grant, ?_⟩
  · intro h
    have check : oneCode.all (fun op => decide (op ≠ negMask)) = true := by decide +kernel
    have impossible := List.all_eq_true.mp check _ h
    simp at impossible
  · have limbs : (fun i => s.mem.readSize .q (s.regs.get .r15 + BitVec.ofNat 64 (40 + 8*i))) =
          (fun i => s.mem.readSize .q (s.regs.get .r15 + 40#64 + BitVec.ofNat 64 (8*i))) := by
        funext i
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rw [show (execute oneCode s).mem = _ from copied.memory, dst, limbs]

def initializedX (s : Cpu) := execute (zeroBlock 0 4) s
def initializedY (s : Cpu) := execute oneCode (initializedX s)
def initializedZ (s : Cpu) := execute (zeroBlock 64 4) (initializedY s)
def initialized (s : Cpu) := execute counterCode (initializedZ s)

def initializeEvents (s : Cpu) : List Event :=
  wrapperEvents (zeroBlock 0 4) s ++ wrapperEvents oneCode (initializedX s) ++
    wrapperEvents (zeroBlock 64 4) (initializedY s) ++ wrapperEvents counterCode (initializedZ s)

structure Initialized {base : Val} (inv : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = base + 0x11e#64
  live : t.ms = none
  rsp : t.regs.get .rsp = coreSP inv.cpu
  output : t.regs.get .rbx = (destination inv.cpu).base
  scalar : t.regs.get .rbp = (scalar inv.cpu).base
  counter : t.regs.get .r12 = 255#64
  values : ∀ i : Fin 3, ValueAt t.mem (coordinate inv.cpu i).base =
    if i.val = 1 then 0x1000003d1 else 0
  frame : ∀ p, ¬(localRegion inv.cpu .accumulator).Contains p → t.mem.read p = s.mem.read p
  shared : Shared inv t

private theorem coordinate_disjoint {s : Cpu} (valid : (stack s).Valid) (i j : Fin 3)
    (different : i ≠ j) : (coordinate s i).Disjoint (coordinate s j) := by
  have hi := i.isLt
  have hj := j.isLt
  have ne : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  have ordered (a b : Fin 3) (lt : a.val < b.val) : (coordinate s a).Disjoint (coordinate s b) := by
    have hb := b.isLt
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (local_valid valid _)
      (by omega) (by change 32*b.val+32 ≤ 96; omega)
  by_cases lt : i.val < j.val
  · exact ordered i j lt
  · exact fun p h => ordered j i (by omega) p ⟨h.2, h.1⟩

theorem counter_effect (s : Cpu) (live : s.ms = none) :
    execute counterCode s =
      {s with regs := s.regs.set .r12 255#64, rip := s.rip + 6#64} := by
  change step ⟨.mov .d (.reg .r12) (.imm 255), 6⟩ s = _
  have running : s.stopped = false := by simp [Cpu.stopped, live]
  have lock : (Op.mov .d (.reg .r12) (.imm 255)).lockIllegal = false := by decide +kernel
  have form : wellFormed2 (.reg .r12) (.imm 255) = true := by decide +kernel
  simp only [step, running, lock, form, Bool.not_true, Bool.false_eq_true, if_false,
    Cpu.writeOperand, Cpu.readOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc]
  rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem initialize_accumulator {base : Val} (inv : Invocation base) {s : Cpu} (before : Captured inv s) :
    LinkedReplay (familyAt base) inv.authority s (initializeEvents s) (initialized s) ∧
      Initialized inv s (initialized s) := by
  let x := initializedX s
  let y := initializedY s
  let z := initializedZ s
  let out := initialized s
  obtain ⟨xRights, xEffect⟩ := zero_block (a := inv.authority) s 0 4 before.live (zero_grants before.rsp 0)
  have xRun := fragment_replay initializeX_decodes before.pc (before.shared.image .wrapper)
    (inv.code .wrapper) xRights xEffect.live
  have xShared := before.shared.progress xRun
  have xSP : x.regs.get .rsp = coreSP inv.cpu := by
    rw [show x.regs = s.regs from xEffect.regs, before.rsp]
  have xField : x.regs.get .r15 = (modulus base).base := by
    rw [show x.regs = s.regs from xEffect.regs, before.field]
  have xPC : x.rip = base + 0xd0#64 := by
    rw [show x.rip = _ from xEffect.pc, before.pc, BitVec.add_assoc]
    rfl
  obtain ⟨yRights, yMemory⟩ := copy_from_field xSP xField xEffect.live
  have yControl : Crypto.P256.ModPow.X86_64.CopyControl x y 36#64 :=
    copy_control x .r15 .rsp 40 32 (fun _ => 4) (fun _ => 5) 4 xEffect.live (by decide)
  have yRun := fragment_replay initializeY_decodes xPC (xShared.image .wrapper)
    (inv.code .wrapper) yRights yControl.live
  have yShared := xShared.progress yRun
  have ySP := (yControl.regs .rsp (by decide)).trans xSP
  have yPC : y.rip = base + 0xf4#64 := by
    rw [yControl.pc, xPC, BitVec.add_assoc]
    rfl
  obtain ⟨zRights, zEffect⟩ := zero_block (a := inv.authority) y 64 4 yControl.live (zero_grants ySP 2)
  have zRun := fragment_replay initializeZ_decodes yPC (yShared.image .wrapper)
    (inv.code .wrapper) zRights zEffect.live
  have zShared := yShared.progress zRun
  have zPC : z.rip = base + 0x118#64 := by
    rw [show z.rip = _ from zEffect.pc, yPC, BitVec.add_assoc]
    rfl
  have counter := counter_effect z zEffect.live
  have live : out.ms = none := by
    change (execute counterCode z).ms = none
    rw [counter]
    exact zEffect.live
  have outRun := fragment_replay index_decodes zPC (zShared.image .wrapper)
    (inv.code .wrapper) (by exact ⟨⟨[], rfl, by simp⟩, trivial⟩) live
  have run := ((xRun.append yRun).append zRun).append outRun
  have outMem : out.mem = z.mem := by
    change (execute counterCode z).mem = z.mem
    rw [counter]
  have outPC : out.rip = base + 0x11e#64 := by
    change (execute counterCode z).rip = _
    rw [counter]
    change z.rip + 6#64 = _
    rw [zPC, BitVec.add_assoc]
    rfl
  have outReg (r : GPR) (ne : r ≠ .r12) (neA : r ≠ .rax) : out.regs.get r = s.regs.get r := by
    change (execute counterCode z).regs.get r = _
    rw [counter]
    change (z.regs.set .r12 255#64).get r = _
    rw [Regs.get_set_ne _ _ _ _ ne.symm, show z.regs = y.regs from zEffect.regs, yControl.regs _ neA,
      show x.regs = s.regs from xEffect.regs]
  have outCounter : out.regs.get .r12 = 255#64 := by
    change (execute counterCode z).regs.get .r12 = _
    rw [counter]
    change (z.regs.set .r12 255#64).get .r12 = 255#64
    rw [Regs.get_set_same]
  have xMemory : x.mem = writes s.mem (coordinate inv.cpu 0).base (fun _ => 0#64) 4 := by
    rw [show x.mem = _ from xEffect.memory, before.rsp, coord_base]
    rfl
  have zMemory : z.mem = writes y.mem (coordinate inv.cpu 2).base (fun _ => 0#64) 4 := by
    rw [show z.mem = _ from zEffect.memory, ySP, coord_base]
    rfl
  have outside (m m' : Mem) (i : Fin 3) (f : Nat → Val)
      (changed : m' = writes m (coordinate inv.cpu i).base f 4)
      (p : Val) (hp : ¬(coordinate inv.cpu i).Contains p) : m'.read p = m.read p := by
    rw [changed]
    exact four_writes_outside m _ (coord_valid inv.stackValid i) (by change 32 ≤ 32; decide) f p hp
  have xFrame := outside _ _ 0 _ xMemory
  have yFrame := outside _ _ 1 _ yMemory
  have zFrame := outside _ _ 2 _ zMemory
  have coordFrame (m m' : Mem) (i j : Fin 3) (ne : i ≠ j)
      (frame : ∀ p, ¬(coordinate inv.cpu i).Contains p → m'.read p = m.read p) :
      ValueAt m' (coordinate inv.cpu j).base = ValueAt m (coordinate inv.cpu j).base := by
    have same := Secp256k1PointAdd.X86_64.read_value_agree (coord_valid inv.stackValid j)
      0 (by change 0 + 32 ≤ 32; decide)
      (fun p hp => frame p (fun hi => coordinate_disjoint inv.stackValid i j ne p ⟨hi, hp⟩))
    simpa only [BitVec.add_zero] using same
  have yValue : ValueAt y.mem (coordinate inv.cpu 1).base = 0x1000003d1 := by
    have memory : y.mem = writes x.mem (coordinate inv.cpu 1).base
        (fun i => x.mem.readSize .q (((modulus base).base + 40#64) + BitVec.ofNat 64 (8*i))) 4 := by
      rw [xField] at yMemory
      exact yMemory
    rw [value_agrees_with_limbs, memory, copied_limbs, ← value_agrees_with_limbs]
    exact xShared.one
  refine ⟨run, ⟨outPC, live, (outReg .rsp (by decide) (by decide)).trans before.rsp,
    (outReg .rbx (by decide) (by decide)).trans before.output,
    (outReg .rbp (by decide) (by decide)).trans before.scalar, outCounter, ?_, ?_,
    before.shared.progress run⟩⟩
  · intro i
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by
      have hi := i.isLt
      have o : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases o with a | b | c
      · exact Or.inl (Fin.ext a)
      · exact Or.inr (Or.inl (Fin.ext b))
      · exact Or.inr (Or.inr (Fin.ext c))
    rw [outMem]
    rcases casesI with rfl | rfl | rfl
    · exact (coordFrame _ _ 2 0 (by decide) zFrame).trans
        ((coordFrame _ _ 1 0 (by decide) yFrame).trans (zero_value xMemory))
    · exact (coordFrame _ _ 2 1 (by decide) zFrame).trans yValue
    · exact zero_value zMemory
  · intro p hp
    rw [outMem]
    have off (i : Fin 3) : ¬(coordinate inv.cpu i).Contains p :=
      fun h => hp (coord_inside inv.stackValid i p h)
    exact (zFrame p (off 2)).trans ((yFrame p (off 1)).trans (xFrame p (off 0)))

end Discv5.Imported.Secp256k1PointMul.X86_64
