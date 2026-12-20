import ImportedProofs.Secp256k1Sign.RecordPublicX86_64
import Proofs.Discv5ChallengeFindX86_64Expiry

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxRecDepth 42000
set_option maxHeartbeats 22000000

def payloadGuard : List Instr := [move .rbp .rax,
  ⟨.bin .sub .q (.reg .rbp) (.reg .rsp),3⟩,⟨.mov .d (.reg .rax) (.imm 4),5⟩,
  ⟨.bin .cmp .q (.reg .rbp) (.imm 233),7⟩,⟨.jcc .a 208,6⟩]

def recordGuard : List Instr := [⟨.bin .sub .q (.reg .rax) (.reg .r12),3⟩,
  move .rdx .rax,⟨.mov .d (.reg .rax) (.imm 4),5⟩,
  ⟨.bin .cmp .q (.reg .rdx) (.imm 300),7⟩,⟨.jcc .a 24,2⟩]

theorem guard_decode (l : LinkLayout) :
    [95,98,101,106,113,283,286,289,294,301].map (decodeAt l) =
      (payloadGuard ++ recordGuard).map some := by
  cases l <;> decide +kernel

variable {s : Cpu} {base : Val} {n : Nat}

theorem payload_guard (live : s.ms = none) (pc : s.rip = base + 95) (small : n ≤ 1353)
    (target : canonical (base + 327) = true)
    (cursor : s.regs.rax = s.regs.rsp + BitVec.ofNat 64 n) :
    let t := execute payloadGuard s
    t.rip = base + (if 233 < n then 327 else 119) ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.flags.df = s.flags.df ∧
      t.regs.rax = 4 ∧ t.regs.rbp = BitVec.ofNat 64 n := by
  let v := BitVec.ofNat 64 n
  let q := execute (payloadGuard.take 4) s
  have effect : q.rip = base + 113 ∧ q.mem = s.mem ∧ q.ms = none ∧ q.regs.rsp = s.regs.rsp ∧
      q.regs.rbx = s.regs.rbx ∧ q.flags.df = s.flags.df ∧ q.regs.rax = 4 ∧ q.regs.rbp = v ∧
      q.flags = Flags.sub .q v 233 (Flags.sub .q s.regs.rax s.regs.rsp s.flags) := by
    have sub : s.regs.rax - s.regs.rsp = v := by rw [cursor];dsimp [v];bv_omega
    have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp only [q,payloadGuard,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
    rw [move_effect _ .rbp .rax live,step_sub_reg_reg .q .rbp .rsp (by exact live),
      step_mov_reg_imm .d .rax 4 (by exact live),step_cmp_reg_imm .q .rbp 233 (by exact live)]
    simp [Cpu.getReg,Value.writeView_q,Flags.subResult,Regs.set,Regs.get,Value.trunc,Size.mask,mask,
      sub,pc,BitVec.add_assoc,live]
    exact ⟨rfl,rfl⟩
  obtain ⟨ip,mem,ok,sp,ptr,df,code,size,flags⟩ := effect
  have dst : q.rip + BitVec.ofNat 64 6 + 208 = base + 327 := by simp [ip,BitVec.add_assoc]
  have cmp : Cc.a.eval q.flags = decide (233 < n) := by
    rw [flags,Discv5.ChallengeFind.X86_64.above]
    change decide (233 < v.toNat) = _
    rw [show v.toNat = n from Nat.mod_eq_of_lt (by omega)]
  have last : execute payloadGuard s = step ⟨.jcc .a 208,6⟩ q := rfl
  rw [last]
  rw [step_jcc .a 208 ok (fun _ => dst.symm ▸ target),cmp]
  by_cases big : 233 < n
  · simp only [decide_eq_true big,if_true,if_pos big]
    exact ⟨dst,mem,ok,sp,ptr,df,code,size⟩
  · simp only [decide_eq_false big,Bool.false_eq_true,if_false,if_neg big]
    refine ⟨?_,mem,ok,sp,ptr,df,code,size⟩
    change q.rip + 6 = _
    rw [ip,BitVec.add_assoc];rfl

theorem record_guard (live : s.ms = none) (pc : s.rip = base + 283) (small : n ≤ 1353)
    (target : canonical (base + 327) = true)
    (cursor : s.regs.rax = s.regs.r12 + BitVec.ofNat 64 n) :
    let t := execute recordGuard s
    t.rip = base + (if 300 < n then 327 else 303) ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.flags.df = s.flags.df ∧
      t.regs.rax = 4 ∧ t.regs.rdx = BitVec.ofNat 64 n := by
  let v := BitVec.ofNat 64 n
  let q := execute (recordGuard.take 4) s
  have effect : q.rip = base + 301 ∧ q.mem = s.mem ∧ q.ms = none ∧ q.regs.rsp = s.regs.rsp ∧
      q.regs.rbx = s.regs.rbx ∧ q.flags.df = s.flags.df ∧ q.regs.rax = 4 ∧ q.regs.rdx = v ∧
      q.flags = Flags.sub .q v 300 (Flags.sub .q s.regs.rax s.regs.r12 s.flags) := by
    have sub : s.regs.rax - s.regs.r12 = v := by rw [cursor];dsimp [v];bv_omega
    have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp only [q,recordGuard,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
    rw [step_sub_reg_reg .q .rax .r12 live,move_effect _ .rdx .rax (by exact live),
      step_mov_reg_imm .d .rax 4 (by exact live),step_cmp_reg_imm .q .rdx 300 (by exact live)]
    simp [Cpu.getReg,Value.writeView_q,Flags.subResult,Regs.set,Regs.get,Value.trunc,Size.mask,mask,
      sub,pc,BitVec.add_assoc,live]
    exact ⟨rfl,rfl⟩
  obtain ⟨ip,mem,ok,sp,ptr,df,code,size,flags⟩ := effect
  have dst : q.rip + BitVec.ofNat 64 2 + 24 = base + 327 := by simp [ip,BitVec.add_assoc]
  have cmp : Cc.a.eval q.flags = decide (300 < n) := by
    rw [flags,Discv5.ChallengeFind.X86_64.above]
    change decide (300 < v.toNat) = _
    rw [show v.toNat = n from Nat.mod_eq_of_lt (by omega)]
  have last : execute recordGuard s = step ⟨.jcc .a 24,2⟩ q := rfl
  rw [last]
  rw [step_jcc .a 24 ok (fun _ => dst.symm ▸ target),cmp]
  by_cases big : 300 < n
  · simp only [decide_eq_true big,if_true,if_pos big]
    exact ⟨dst,mem,ok,sp,ptr,df,code,size⟩
  · simp only [decide_eq_false big,Bool.false_eq_true,if_false,if_neg big]
    refine ⟨?_,mem,ok,sp,ptr,df,code,size⟩
    change q.rip + 2 = _
    rw [ip,BitVec.add_assoc];rfl

end Discv5.RecordBuild.X86_64
