import ImportedProofs.Discv5LookupAdvance.X86_64Guard
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem lookup_difference (l : Layout) (k : Fin 4) :
    (lookupArea l k).base - (l.state + 238000) = BitVec.ofNat 64 (1848*k.val) := by
  change l.state + BitVec.ofNat 64 (238000 + 1848*k.val) - (l.state + 238000) = _
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  change ((l.state + 238000) + BitVec.ofNat 64 (1848*k.val) - (l.state + 238000)) = _
  rw [BitVec.add_comm (l.state + 238000),BitVec.add_sub_cancel]

open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

theorem divide_features {k : Fin 4} (live : s.ms = none)
    (lo : s.regs.rax = BitVec.ofNat 64 (1848*k.val))
    (hi : s.regs.rdx = 0#64) (denom : s.regs.rcx = 1848#64) :
    fixedRegs (divided s) = fixedRegs s ∧
    (divided s).regs.rsp = s.regs.rsp ∧ (divided s).regs.rbx = s.regs.rbx ∧
    (divided s).regs.r15 = s.regs.r15 ∧ (divided s).mem = s.mem ∧ (divided s).ms = none := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [divided,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.mdHi,Cpu.undefBit,
    Oracle.draw,Cpu.setFlags,Cpu.setMdPair,Cpu.setReg,Cpu.setRip,Regs.set,Regs.get,Value.trunc,
    Size.mask,full,lo,hi,denom,quotient]
  rfl

open Discv5.ChallengeFind.X86_64 (zeroRegister)

def postDivide (base sp : Address) (k : Fin 4) (w : Cpu) :=
  let y := putWord w (sitePC base 19) sp (BitVec.ofNat 64 k.val)
  zeroRegister (zeroRegister y .rbp (sitePC base 20)) .r12 (sitePC base 21)

theorem post_fields (o : Start l i peers d code initial) (h : Pinned l i code initial (sitePC initial.rip 11) s)
    (w : Cpu) (fix : fixedRegs w = fixedRegs s) (sp : w.regs.rsp = s.regs.rsp)
    (peer : w.regs.rbx = s.regs.rbx) (work : w.regs.r15 = s.regs.r15)
    (mem : w.mem = s.mem) (live : w.ms = none) :
    let t := postDivide initial.rip s.regs.rsp i.lookup w
    Counting l i code initial 0 0 t ∧ SaveFrame l code (byteView s.mem) (byteView t.mem) := by
  let t := postDivide initial.rip s.regs.rsp i.lookup w
  have sp' : t.regs.rsp = s.regs.rsp := sp
  have stored : t.mem = s.mem.writeSize .q s.regs.rsp (BitVec.ofNat 64 i.lookup.val) :=
    congrArg (fun m : Mem => m.writeSize .q s.regs.rsp (BitVec.ofNat 64 i.lookup.val)) mem
  have keep (q : Address) (miss : ∀ k < 8, q ≠ (outer l).base + BitVec.ofNat 64 k) :
      (byteView t.mem).read8 q = (byteView s.mem).read8 q := by
    rw [stored,h.slot_base o]
    exact writeN_outside _ _ _ _ 8 miss
  have root : (outer l).bytes = 80 := by unfold outer; rw [o.arch]
  refine ⟨⟨⟨⟨rfl,(congrArg (· - 8#64) sp').trans h.sp,work.trans h.work,
    fix.trans h.fixed,live,?_,peer.trans h.lookup⟩,?_⟩,rfl,rfl⟩,?_⟩
  · intro q hit miss
    exact (keep q miss).trans (h.frame q hit miss)
  · change t.mem.readSize .q t.regs.rsp = _
    rw [stored,sp']
    exact read_write_word _ _ _
  · intro q _ outside
    apply keep
    intro k hk eq
    exact outside (eq.symm ▸ mem_byte o.envelope.outer_valid (by omega : k < (outer l).bytes))

theorem indexed_fields (o : Start l i peers d code initial) (h : Pinned l i code initial (sitePC initial.rip 11) s) :
    let t := indexed initial.rip i.lookup (table initial.rip l.state s)
    Counting l i code initial 0 0 t ∧
    SaveFrame l code (byteView s.mem) (byteView t.mem) := by
  let u := table initial.rip l.state s
  let v := divisor initial.rip u
  have lo : v.regs.rax = BitVec.ofNat 64 (1848*i.lookup.val) := by
    simp only [v,divisor,movePC,difference,ChallengeFind.X86_64.zeroRegister,u,table,addRegister,Regs.get,Regs.set]
    rw [h.lookup,lookup_difference]
  have hi : v.regs.rdx = 0#64 := by
    simp only [v,divisor,movePC,ChallengeFind.X86_64.zeroRegister,Regs.set]
    rfl
  have vlive : v.ms = none := by
    simp only [v,divisor,movePC,difference,ChallengeFind.X86_64.zeroRegister,u,table,addRegister]
    exact h.live
  obtain ⟨fix,sp,peer,work,mem,live⟩ := divide_features (s := v) vlive lo hi rfl
  have same : v.regs.rsp = s.regs.rsp ∧ v.regs.rbx = s.regs.rbx ∧ v.regs.r15 = s.regs.r15 ∧ v.mem = s.mem := by
    simp only [v,divisor,movePC,difference,ChallengeFind.X86_64.zeroRegister,u,table,addRegister,Regs.set,and_self]
  rw [same.1] at sp
  rw [same.2.1] at peer
  rw [same.2.2.1] at work
  rw [same.2.2.2] at mem
  have usp : u.regs.rsp = s.regs.rsp := by simp only [u,table,movePC,addRegister,Regs.set]
  have fixed : fixedRegs v = fixedRegs s := by
    have a (x : Cpu) (r : GPR) (n z : Address) : fixedRegs (movePC x r n z) = fixedRegs x := rfl
    have b (x : Cpu) (r : GPR) (n z : Address) : fixedRegs (addRegister x r n z) = fixedRegs x := rfl
    have c (x : Cpu) (r : GPR) (z : Address) : fixedRegs (zeroRegister x r z) = fixedRegs x := rfl
    have d' (x : Cpu) (z : Address) : fixedRegs (difference x z) = fixedRegs x := rfl
    simp only [v,divisor,u,table,a,b,c,d']
  change Counting l i code initial 0 0 (postDivide initial.rip u.regs.rsp i.lookup (divided v)) ∧
    SaveFrame l code (byteView s.mem) (byteView (postDivide initial.rip u.regs.rsp i.lookup (divided v)).mem)
  rw [usp]
  exact post_fields o h (divided v) (fix.trans fixed) sp peer work mem live

end Discv5.LookupAdvance.X86_64
