import ImportedProofs.Secp256k1Verify.X86_64.PublicStores
import ImportedProofs.Secp256k1Verify.X86_64.PrepareStage
import ImportedProofs.Secp256k1Verify.X86_64.DecisionPath
import Proofs.P256ModPow.X86CopyAccess

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X25519.Invert.X86_64 (copyPrefix)
open Crypto.P256.ModPow.X86_64 (copy_public)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

private theorem LocalTraceAt.same_pc {s t u v : Cpu} {off : Nat} (a : LocalTraceAt s u off)
    (b : LocalTraceAt t v off) (pc : s.rip = t.rip) : u.rip = v.rip := by rw [a.pc,b.pc,pc]

private theorem LocalTraceAt.same_sp {s t u v : Cpu} {off : Nat} (a : LocalTraceAt s u off)
    (b : LocalTraceAt t v off) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    u.regs.get .rsp = v.regs.get .rsp := by rw [a.sp,b.sp,sp]

private theorem flag_trace {ops : List Instr} {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) (forms : ∀ i ∈ ops, RegisterFlags i) :
    flagEvents ops s = flagEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    have left := flag_advance (forms i List.mem_cons_self) s liveS
    have right := flag_advance (forms i List.mem_cons_self) t liveT
    simp only [flagEvents,pc]
    rw [ih (left.1.trans ((congrArg (· + BitVec.ofNat 64 i.len) pc).trans right.1.symm))
      left.2 right.2 (fun j hit => forms j (List.mem_cons_of_mem i hit))]

private structure LinearAddress (base : GPR) (i : Instr) : Prop where
  observe : ∀ {s t : Cpu}, s.regs.get base = t.regs.get base →
    Image.parent.observes s i = Image.parent.observes t i
  step : ∀ (s : Cpu), s.ms = none → (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len ∧
    (X86.step i s).regs.get base = s.regs.get base ∧ (X86.step i s).ms = none

private theorem linear_trace {ops : List Instr} {s t : Cpu} {base : GPR}
    (pc : s.rip = t.rip) (ptr : s.regs.get base = t.regs.get base)
    (liveS : s.ms = none) (liveT : t.ms = none) (checked : ∀ i ∈ ops, LinearAddress base i) :
    parentTrace ops s = parentTrace ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    let shape := checked i List.mem_cons_self
    have a := shape.step s liveS
    have b := shape.step t liveT
    simp only [parentTrace,pc,shape.observe ptr]
    rw [ih (a.1.trans ((congrArg (· + BitVec.ofNat 64 i.len) pc).trans b.1.symm))
      (a.2.1.trans (ptr.trans b.2.1.symm)) a.2.2 b.2.2
      (fun j hit => checked j (List.mem_cons_of_mem i hit))]

private theorem move_linear (base dst src : GPR) (kept : base ≠ dst) :
    LinearAddress base (move dst src) := by
  constructor
  · intros
    rfl
  · intro s live
    rw [move_effect _ _ _ live]
    exact ⟨rfl,Regs.get_set_ne _ _ _ _ kept.symm,live⟩

private theorem subtract_linear (carry : Bool) (dst : GPR) (off : Val) (w : Nat) (kept : dst ≠ .r15) :
    LinearAddress .r15 ⟨.bin (if carry then .sbb else .sub) .q (.reg dst) (.mem (fromReg .r15 off)),w⟩ := by
  constructor
  · intro s t ptr
    cases carry <;> simp [Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,fromReg,ptr]
  · intro s live
    cases carry
    · simp only [Bool.false_eq_true,if_false]
      rw [step_sub_operand _ _ _ _ live rfl]
      exact ⟨rfl,Regs.get_set_ne _ _ _ _ kept,live⟩
    · simp only [if_true]
      rw [step_sbb_operand _ _ _ _ live rfl]
      exact ⟨rfl,Regs.get_set_ne _ _ _ _ kept,live⟩

private theorem subtract_trace {s t : Cpu} (pc : s.rip = t.rip) (table : s.regs.get .r15 = t.regs.get .r15)
    (liveS : s.ms = none) (liveT : t.ms = none) : parentTrace subtractOrder s = parentTrace subtractOrder t := by
  apply linear_trace pc table liveS liveT
  intro i hit
  simp only [subtractOrder,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact move_linear _ _ _ (by decide)
  · exact subtract_linear false _ _ _ (by decide)
  · exact move_linear _ _ _ (by decide)
  · exact subtract_linear true _ _ _ (by decide)
  · exact move_linear _ _ _ (by decide)
  · exact subtract_linear true _ _ _ (by decide)
  · exact move_linear _ _ _ (by decide)
  · exact subtract_linear true _ _ _ (by decide)

theorem reduction_public {s t : Cpu} (pc : s.rip = t.rip) (table : s.regs.get .r15 = t.regs.get .r15)
    (liveS : s.ms = none) (liveT : t.ms = none) : reducedTrace s = reducedTrace t := by
  have a := subtract_effect s liveS
  have b := subtract_effect t liveT
  rw [reducedTrace,reducedTrace,subtract_trace pc table liveS liveT,
    flag_trace (by rw [a.pc,b.pc,pc]) a.live b.live (by
      intro i hit
      simp only [selectReduced,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl <;> exact .move _ _ _)]

private theorem hash_prefix_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ptr : s.regs.get .r13 = t.regs.get .r13) (liveS : s.ms = none) (liveT : t.ms = none) :
    hashPrefixTrace s = hashPrefixTrace t := by
  have a : StoredScalar 0x240#64 s (storedS s) := store_scalar_effect s _ liveS
  have b : StoredScalar 0x240#64 t (storedS t) := store_scalar_effect t _ liveT
  rw [hashPrefixTrace,hashPrefixTrace,store_scalar_public 0x240#64 pc sp liveS liveT,
    read_be_public .r13 0 4 (by decide) (by decide) (by decide)
      (by rw [a.pc,b.pc,pc]) (by rw [a.registers,b.registers,ptr]) (a.live.trans liveS) (b.live.trans liveT)]

theorem HashTrace.public {s t u v : Cpu} (same : SamePublic s t) {x y : List Event}
    (a : HashTrace s u x) (b : HashTrace t v y) : x = y := by
  rw [a.exactTrace,b.exactTrace,
    hash_prefix_public (a.start.same_pc b.start same.pc) (a.start.same_sp b.start same.sp)
      (by rw [a.pointer,b.pointer,same.hash]) a.start.live b.start.live,
    reduction_public (by rw [a.loadedPC,b.loadedPC,same.pc])
      (by rw [a.loadedOrder,b.loadedOrder,same.pc]) a.loadedLive b.loadedLive,
    store_scalar_public 0x260#64 (a.savedAt.same_pc b.savedAt same.pc)
      (a.savedAt.same_sp b.savedAt same.sp) a.savedAt.live b.savedAt.live]

private theorem copy_trace_eq (src dst : GPR) (fromOff toOff : Nat) (loads stores : Nat → Nat) (n : Nat)
    (s : Cpu) : parentTrace (copyPrefix src dst fromOff toOff loads stores n) s =
      publicEvents (copyPrefix src dst fromOff toOff loads stores n) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [copyPrefix,trace_append,Crypto.X25519.Mul.X86_64.publicEvents_append,ih]
    rfl

private theorem copy_trace {s t : Cpu} (src : GPR) (srcKept : src ≠ .rax)
    (fromOff toOff : Nat) (loads stores : Nat → Nat) (n : Nat) (liveS : s.ms = none)
    (liveT : t.ms = none) (pc : s.rip = t.rip) (srcEq : s.regs.get src = t.regs.get src)
    (dstEq : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace (copyPrefix src .rsp fromOff toOff loads stores n) s =
      parentTrace (copyPrefix src .rsp fromOff toOff loads stores n) t := by
  rw [copy_trace_eq,copy_trace_eq]
  exact copy_public src .rsp fromOff toOff loads stores n liveS liveT srcKept (by decide) pc srcEq dstEq

private theorem initialize_linear (x off : Val) : LinearAddress .rsp (storeImmediate x off) := by
  constructor
  · intro s t ptr
    simp [storeImmediate,Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,ptr]
  · intro s live
    rw [initialize_word _ _ _ live]
    exact ⟨rfl,rfl,live⟩

private theorem initialize_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace initializeScalarOne s = parentTrace initializeScalarOne t := by
  apply linear_trace pc sp liveS liveT
  intro i hit
  simp only [initializeScalarOne,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> exact initialize_linear _ _

private theorem address_copy_public {s t : Cpu} (off : Val) (fromOff toOff : Nat) (loads stores : Nat → Nat)
    (n : Nat) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace ([globalAddress off] ++ copyPrefix .rdx .rsp fromOff toOff loads stores n) s =
      parentTrace ([globalAddress off] ++ copyPrefix .rdx .rsp fromOff toOff loads stores n) t := by
  have a := global_address_effect s off liveS
  have b := global_address_effect t off liveT
  have copy := copy_trace .rdx (by decide) fromOff toOff loads stores n
    (show (step (globalAddress off) s).ms = none by rw [a]; exact liveS)
    (show (step (globalAddress off) t).ms = none by rw [b]; exact liveT)
    (by rw [a,b,pc]) (by rw [a,b,Regs.get_set_same,Regs.get_set_same,pc])
    (by rw [a,b,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide)]; exact sp)
  change (s.rip,globalAddress off,[]) ::
    parentTrace (copyPrefix .rdx .rsp fromOff toOff loads stores n) (step (globalAddress off) s) =
      (t.rip,globalAddress off,[]) ::
        parentTrace (copyPrefix .rdx .rsp fromOff toOff loads stores n) (step (globalAddress off) t)
  rw [pc,copy]

theorem PrepareTrace.public {s t u v : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {x y : List Event} (a : PrepareTrace s u x) (b : PrepareTrace t v y) : x = y := by
  obtain ⟨_,_,_,a₁,a₂,a₃,a₄,ao,rfl⟩ := a
  obtain ⟨_,_,_,b₁,b₂,b₃,b₄,bo,rfl⟩ := b
  rw [initialize_public (a₁.same_pc b₁ pc) (a₁.same_sp b₁ sp) a₁.live b₁.live,
    radix_copy_definition,coordinates_copy_definition,height_copy_definition,
    copy_trace .r15 (by decide) 0x48 0x320 (fun _ => 4) (fun _ => 8) 4 a₂.live b₂.live
      (a₂.same_pc b₂ pc) (by rw [ao,bo,pc]) (a₂.same_sp b₂ sp),
    address_copy_public _ 0 0x60 (fun i => if i = 0 then 3 else 4) (fun i => if i < 4 then 5 else 8) 8
      (a₃.same_pc b₃ pc) (a₃.same_sp b₃ sp) a₃.live b₃.live,
    address_copy_public _ 0x28 0xa0 (fun _ => 4) (fun _ => 8) 4
      (a₄.same_pc b₄ pc) (a₄.same_sp b₄ sp) a₄.live b₄.live]

private theorem affine_load_linear (dst : GPR) (off : Val) (kept : dst ≠ .rsp) :
    LinearAddress .rsp (loadWord dst .rsp off 8) := by
  constructor
  · intro s t ptr
    simp [loadWord,fromReg,Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,ptr]
  · intro s live
    rw [load_word_effect _ _ _ _ _ live]
    exact ⟨rfl,Regs.get_set_ne _ _ _ _ kept,live⟩

private theorem affine_load_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : parentTrace loadAffineX s = parentTrace loadAffineX t := by
  apply linear_trace pc sp liveS liveT
  intro i hit
  simp only [loadAffineX,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> exact affine_load_linear _ _ (by decide)

private theorem point_xor_linear (dst : GPR) (off : Val) (kept : dst ≠ .rsp) :
    LinearAddress .rsp (xorSlot dst off) := by
  constructor
  · intro s t ptr
    simp [xorSlot,fromReg,Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,ptr]
  · intro s live
    rw [xor_slot _ _ _ live]
    exact ⟨rfl,Regs.get_set_ne _ _ _ _ kept,live⟩

private theorem point_or_linear (dst src : GPR) (kept : dst ≠ .rsp) :
    LinearAddress .rsp (join dst src) := by
  constructor
  · intros
    rfl
  · intro s live
    rw [join_effect _ _ _ live]
    exact ⟨rfl,Regs.get_set_ne _ _ _ _ kept,live⟩

private theorem point_compare_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : parentTrace comparePoint s = parentTrace comparePoint t := by
  apply linear_trace pc sp liveS liveT
  intro i hit
  simp only [comparePoint,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact point_xor_linear _ _ (by decide) | exact point_or_linear _ _ (by decide)

theorem DecisionTrace.public {s t u v : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {x y : List Event} (a : DecisionTrace s u x) (b : DecisionTrace t v y) : x = y := by
  obtain ⟨_,_,_,a₁,a₂,a₃,a₄,ao,rfl⟩ := a
  obtain ⟨_,_,_,b₁,b₂,b₃,b₄,bo,rfl⟩ := b
  rw [affine_load_public (a₁.same_pc b₁ pc) (a₁.same_sp b₁ sp) a₁.live b₁.live,
    reduction_public (a₂.same_pc b₂ pc) (by rw [ao,bo,pc]) a₂.live b₂.live,
    point_compare_public (a₃.same_pc b₃ pc) (a₃.same_sp b₃ sp) a₃.live b₃.live]
  change _ ++ [(_,_,[])] = _ ++ [(_,_,[])]
  rw [a₄.same_pc b₄ pc]

end Discv5.Imported.Secp256k1Verify.X86_64
