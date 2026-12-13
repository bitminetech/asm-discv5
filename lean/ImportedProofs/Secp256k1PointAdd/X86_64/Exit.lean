import ImportedProofs.Secp256k1PointAdd.X86_64.Entry

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

set_option maxRecDepth 20000

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (writes publicEvents)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset returnSlots popInstruction
  releaseFrame release_step restoredState restored_stack_and_link restored_register restored_live
  frame_saved_word frame_saved_memory)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted restore_grants)
open Crypto.P256.ModPow.X86_64 (copy_grants copy_control empty_grant read_word_of_agreement)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def publication (s : Cpu) : Region := regionSlice (stack s) 408 96

theorem publication_base (s : Cpu) :
    (publication s).base = s.regs.get .rsp - 504#64 + 352#64 := by
  change s.regs.get .rsp - 560#64 + 408#64 = _
  bv_omega

theorem publication_valid {base : Val} (inv : Invocation base) : (publication inv.cpu).Valid :=
  regionSlice_valid _ _ _ inv.stackValid (by decide : 408 + 96 ≤ 560)

theorem publication_within {base : Val} (inv : Invocation base) (p : Val) :
    (publication inv.cpu).Contains p → (stack inv.cpu).Contains p :=
  regionSlice_inside _ _ _ inv.stackValid (by decide : 408 + 96 ≤ 560) p

def publishedAt (s : Cpu) : Cpu := execute publish s
def returnedAt (s : Cpu) : Cpu := execute unwind s

structure Published {base : Val} (inv : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = base + 1421#64
  live : t.ms = none
  stack : t.regs.get .rsp = inv.cpu.regs.get .rsp - 504#64
  frame : ∀ p, ¬ (destination inv.cpu).Contains p → t.mem.read p = s.mem.read p
  values : ∀ i : Fin 3,
    ValueAt t.mem ((destination inv.cpu).base + BitVec.ofNat 64 (32 * i.val)) =
      ValueAt s.mem ((publication inv.cpu).base + BitVec.ofNat 64 (32 * i.val))

set_option maxRecDepth 16000 in
private theorem publish_checked : checkFragment bodyEnd publish = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem published {base : Val} (inv : Invocation base) {s : Cpu}
    (state : BodyState inv s (base + BitVec.ofNat 64 bodyEnd))
    (image : loaded instructions base s) :
    let t := publishedAt s
    LinkedReplay (familyAt base) inv.authority s (publicEvents publish s) t ∧ Published inv s t := by
  let t := publishedAt s
  have src : s.regs.get .rsp + 352#64 = (publication inv.cpu).base := by rw [state.stackAt, publication_base]
  have write : s.regs.get .rbx = (destination inv.cpu).base := state.destinationAt
  have read : Readable inv.authority (publication inv.cpu) :=
    fun p hp => inv.stackRead p (publication_within inv p hp)
  have rights := copy_grants (a := inv.authority) s .rsp .rbx 352 0 (fun _ => 8) (fun i => if i = 0 then 3 else 4)
    12 state.live (by decide) (by decide) (by
      constructor <;> intro i hi
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc, src]
        exact read.window (publication_valid inv) (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega)
      · rw [write, Nat.zero_add]
        exact inv.outputWrite.window inv.destinationValid (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega))
  have copied := publish_effect s state.live (by
    intro i hi j
    rw [write]
    apply caller_outside_delta _ inv.destinationValid
    intro hit
    have inStack : (publication inv.cpu).Contains
        (s.regs.get .rsp + BitVec.ofNat 64 (352 + 8 * i) + BitVec.ofNat 64 j.val) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, src, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (publication_valid inv) _ (by
        change 8 * i + j.val < 96
        have := j.isLt
        omega)
    exact inv.stackOutput _ ⟨publication_within inv _ inStack, hit⟩)
  have control : Crypto.P256.ModPow.X86_64.CopyControl s (execute publish s) 143#64 :=
    copy_control s .rsp .rbx 352 0 (fun _ => 8) (fun i => if i = 0 then 3 else 4)
    12 state.live (by decide)
  have memory : t.mem = writes s.mem (destination inv.cpu).base
      (fun i => s.mem.readSize .q ((publication inv.cpu).base + BitVec.ofNat 64 (0 + 8 * i))) 12 := by
    rw [show t.mem = _ from copied.memory, write, BitVec.add_zero]
    apply congrArg (fun f => writes s.mem (destination inv.cpu).base f 12)
    funext i
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, src, Nat.zero_add]
  have live : t.ms = none := copied.live
  refine ⟨fragment_replay publish_checked state.pcAt image (inv.code .wrapper) rights live,
    ⟨?_, live, (copied.regs _ (by decide)).trans state.stackAt,
      fun p hp => copied_frame inv.destinationValid rfl _ memory p hp, ?_⟩⟩
  · change (execute publish s).rip = _
    rw [control.pc, state.pcAt, BitVec.add_assoc]
    rfl
  · intro i
    have eq := copied_value memory (4 * i.val) (by have := i.isLt; omega)
    have bytes : 8 * (4 * i.val) = 32 * i.val := by omega
    simpa only [bytes, Nat.zero_add] using eq

private theorem pop_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

private theorem unwind_grants {base : Val} (inv : Invocation base) {s t : Cpu}
    (p : Published inv s t) :
    DataGrants inv.authority unwind t := by
  change DataGrants inv.authority (⟨.bin .add .q (.reg .rsp) (.imm 456), 7⟩ ::
    (returnSlots.map popInstruction ++ [returnInstr])) t
  refine ⟨empty_grant rfl, ?_⟩
  rw [release_step _ _ _ p.live]
  apply pop_data
  have saveRead : Readable inv.authority (spills inv.cpu) :=
    fun p hp => inv.stackRead p (spills_within inv p hp)
  have safe : ∀ r ∈ returnSlots, r.1 ≠ GPR.rsp := by decide +kernel
  refine restore_grants returnSlots (spills inv.cpu).base 0 (releaseFrame t 456 7) p.live ?_ safe (by decide) ?_
  · change (t.regs.set .rsp (t.regs.get .rsp + 456#64)).get .rsp = (spills inv.cpu).base + BitVec.ofNat 64 0
    rw [Regs.get_set_same, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, p.stack, spills_base, savedBase]
    bv_omega
  · intro j _ aligned extent
    change j + 8 ≤ 56 at extent
    by_cases saved : j + 8 ≤ 48
    · exact saveRead.window (spills_valid inv) j 8 saved
    · have onlyLink : j = 48 := by omega
      have addr : (spills inv.cpu).base + BitVec.ofNat 64 j = (link inv.cpu).base := by
        rw [onlyLink, spills_base, savedBase, BitVec.sub_add_cancel]
        rfl
      rw [addr]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        inv.linkRead.window inv.linkValid 0 8 (by decide : 0 + 8 ≤ 8)

structure ReturnedToCaller (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

private theorem unwind_checked : checkFragment 1421 unwind = true := by decide +kernel

theorem returned {base : Val} (inv : Invocation base) {s t : Cpu}
    (state : BodyState inv s (base + BitVec.ofNat 64 bodyEnd))
    (p : Published inv s t) (image : loaded instructions base t)
    (saved : ∀ addr, (spills inv.cpu).Contains addr → s.mem.read addr = (pushedMemory inv.cpu 6).read addr) :
    let out := returnedAt t
    LinkedReplay (familyAt base) inv.authority t (publicEvents unwind t) out ∧
    ReturnedToCaller inv.cpu out ∧ out.mem = t.mem := by
  let out := returnedAt t
  have originalLink : t.mem.readSize .q (inv.cpu.regs.get .rsp) = inv.cpu.mem.readSize .q (inv.cpu.regs.get .rsp) := by
    have bytes (q : Val) (h : (link inv.cpu).Contains q) :
        t.mem.read q = inv.cpu.mem.read q :=
      (p.frame q (fun ho => inv.outputLink q ⟨ho, h⟩)).trans
        (state.readonly q (fun hs => inv.stackLink q ⟨hs, h⟩))
    have h := read_word_of_agreement _ _ (link inv.cpu) inv.linkValid bytes 0 (by decide : 0 + 8 ≤ 8)
    simpa [link] using h
  have addr : t.regs.get .rsp + 504#64 = inv.cpu.regs.get .rsp := by rw [p.stack, BitVec.sub_add_cancel]
  have active : canonical (t.mem.readSize .q (t.regs.get .rsp + 504#64)) = true := by
    rw [addr, originalLink]
    exact inv.continuationCanonical
  have effect : returnedAt t = restoredState t 456 7 := unwind_effect t p.live active
  have live : (returnedAt t).ms = none := by rw [effect, restored_live, p.live]
  refine ⟨fragment_replay unwind_checked p.pc image (inv.code .wrapper) (unwind_grants inv p) live, ?_⟩
  rw [effect]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link t 456 7
  refine ⟨⟨?_, ?_, ?_, (restored_live _ _ _).trans p.live⟩, memory⟩
  · rw [sp, p.stack]
    bv_omega
  · rw [pc]
    have same : t.regs.get .rsp + 456#64 + 48#64 = inv.cpu.regs.get .rsp := by
      rw [BitVec.add_assoc]
      exact addr
    change t.mem.readSize .q (t.regs.get .rsp + 456#64 + 48#64) = _
    rw [same, originalLink]
  · intro i
    rw [restored_register]
    have restoreBase : t.regs.get .rsp + 456#64 = (spills inv.cpu).base := by
      rw [p.stack, spills_base, savedBase]
      bv_omega
    change t.mem.readSize .q (t.regs.get .rsp + 456#64 + BitVec.ofNat 64 (savedOffset i)) = _
    rw [restoreBase]
    have offset : savedOffset i + 8 ≤ 48 := by
      change 8 * (5 - i.val) + 8 ≤ 48
      have bound := i.isLt
      omega
    have read := read_word_of_agreement (pushedMemory inv.cpu 6) t.mem _ (spills_valid inv)
      (fun q hit => (p.frame q (fun ho => inv.stackOutput q ⟨spills_within inv q hit, ho⟩)).trans
        (saved q hit)) (savedOffset i) offset
    rw [read, spills_base, ← frame_saved_memory .entry inv.cpu]
    exact frame_saved_word .entry inv.cpu i

end Discv5.Imported.Secp256k1PointAdd.X86_64
