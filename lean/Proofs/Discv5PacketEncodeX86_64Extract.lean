import Proofs.Discv5PacketEncodeX86_64Fork

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def widthDst (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax}, rip := s.rip+3#64}
def widthHeader (s : Cpu) (header : Val) : Cpu :=
  let u := widthDst s
  {u with regs := {u.regs with rcx := header}, rip := u.rip+8#64}
def widthSub (s : Cpu) (header : Val) : Cpu :=
  let u := widthHeader s header
  {u with regs := {u.regs with rcx := header-39#64}, rip := u.rip+4#64, flags := Flags.sub .q header 39#64 u.flags}
def widthLow (s : Cpu) (header : Val) :=
  step ⟨.mov .d (.reg .rax) (.reg .rcx),2⟩ (widthSub s header)
def widthReady (s : Cpu) (header : Val) :=
  step ⟨.shift .shr .d (.reg .rax) (.imm8 8),3⟩ (widthLow s header)

private def widthSlot : Ea := {base := some .rsp,disp := 2344}

def widthTrace (s : Cpu) (header : Val) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.reg .rdi) (.reg .rax),3⟩),
   (widthDst s,⟨.mov .q (.reg .rcx) (.mem widthSlot),8⟩),
   (widthHeader s header,⟨.bin .sub .q (.reg .rcx) (.imm 39),4⟩),
   (widthSub s header,⟨.mov .d (.reg .rax) (.reg .rcx),2⟩),
   (widthLow s header,⟨.shift .shr .d (.reg .rax) (.imm8 8),3⟩)]

private theorem high_byte (x : Val) :
    BitVec.setWidth 8 ((x &&& 4294967295#64 &&& 4294967295#64 &&& 4294967295#64) >>> 8) &&& 255#8 =
      BitVec.setWidth 8 (x >>> 8) := by
  rw [BitVec.and_assoc,BitVec.and_self,BitVec.and_assoc,BitVec.and_self]
  rw [show (255#8) = BitVec.allOnes 8 by rfl,BitVec.and_allOnes]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_and]
  change ((x.toNat &&& (2^32-1)) / 2^8) % 2^8 = (x.toNat / 2^8) % 2^8
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem width_path (rel : Relocations base p calls) (start : Cursor base calls 56 s)
    {header : Val} (word : s.mem.readSize .q (s.regs.rsp+2344#64) = header) :
    let t := widthReady s header
    let n := header-39#64
    Path base s (widthTrace s header) t ∧ Cursor base calls 61 t ∧
    t.regs.rcx = n ∧ t.regs.rax.truncate 8 = (n >>> 8).truncate 8 ∧
    t.regs.rdi = s.regs.rax ∧ t.mem = s.mem := by
  let a := widthDst s
  let b := widthHeader s header
  let c := widthSub s header
  let d := widthLow s header
  have ca : Cursor base calls 57 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have cb : Cursor base calls 58 b := by
    refine ⟨start.live,?_,start.image⟩
    change a.rip + 8#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]; rfl
  have cc : Cursor base calls 59 c := by
    refine ⟨start.live,?_,start.image⟩
    change b.rip + 4#64 = _
    rw [cb.pc,sitePC,BitVec.add_assoc]; rfl
  have e0 : step ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩ s = a := by
    rw [step_mov_reg_reg .q .rdi .rax start.live]
    simp [a,widthDst,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  have e1 : step ⟨.mov .q (.reg .rcx) (.mem widthSlot),8⟩ a = b := by
    rw [step_mov_reg_mem .q .rcx _ ca.live rfl]
    have addr : widthSlot.addr a (a.rip + 8#64) = s.regs.rsp + 2344#64 := by
      simp [widthSlot,Ea.addr,Ea.offset,a,widthDst,Regs.get]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl,addr]
    simp [a,b,widthHeader,widthDst,Value.writeView_q,word,Regs.set]
  have e2 : step ⟨.bin .sub .q (.reg .rcx) (.imm 39),4⟩ b = c := by
    rw [Discv5.Bucket.X86_64.immediate_sub _ _ _ _ cb.live]
    simp [b,c,widthHeader,widthSub,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.set,Regs.get,Value.writeView_q]
  have lo : d.ms = none ∧ d.rip = c.rip + 2#64 ∧ d.mem = s.mem ∧ d.regs.rcx = header-39#64 ∧
      d.regs.rax = (header-39#64) &&& 4294967295#64 ∧ d.regs.rdi = s.regs.rax := by
    change let u := step ⟨.mov .d (.reg .rax) (.reg .rcx),2⟩ c
           u.ms = none ∧ u.rip = c.rip+2#64 ∧ u.mem = s.mem ∧ u.regs.rcx = header-39#64 ∧
           u.regs.rax = (header-39#64) &&& 4294967295#64 ∧ u.regs.rdi = s.regs.rax
    rw [step_mov_reg_reg .d .rax .rcx cc.live]
    simp [Cpu.getReg,Regs.get,Regs.set,Value.writeView,Value.trunc,Size.mask,c,
      widthSub,widthHeader,widthDst,start.live]
    rw [BitVec.and_assoc,BitVec.and_self]
  have cd : Cursor base calls 60 d := by
    refine ⟨lo.1,?_,by rw [lo.2.2.1]; exact start.image⟩
    rw [lo.2.1,cc.pc,sitePC,BitVec.add_assoc]; rfl
  refine ⟨start.more rel rfl e0 (ca.more rel rfl e1 (cb.more rel rfl e2
    (cc.more rel rfl rfl (cd.more rel rfl rfl (.done _))))),?_⟩
  change let t := step ⟨.shift .shr .d (.reg .rax) (.imm8 8),3⟩ d
         Cursor base calls 61 t ∧ t.regs.rcx = header-39#64 ∧
         t.regs.rax.truncate 8 = ((header-39#64) >>> 8).truncate 8 ∧
         t.regs.rdi = s.regs.rax ∧ t.mem = s.mem
  rw [step_shift_reg_nonzero _ _ _ _ cd.live (by decide)]
  refine ⟨⟨cd.live,?_,cd.image⟩,lo.2.2.2.1,?_,lo.2.2.2.2.2,lo.2.2.1⟩
  · change d.rip + 3#64 = _
    rw [cd.pc,sitePC,BitVec.add_assoc]; rfl
  · simp [Cpu.getReg,Regs.get,Regs.set,
      Value.writeView,Value.trunc,Size.mask,Flags.shiftCount,lo.2.2.2.2.1]
    exact high_byte _

end Discv5.PacketEncode.X86_64
