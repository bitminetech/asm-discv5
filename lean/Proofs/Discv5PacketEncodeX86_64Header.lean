import Proofs.Discv5PacketEncodeX86_64Auth

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.Bucket.X86_64 (writeN_outside read_write_word read_word_unchanged)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def SeparateWord (base addr : Val) :=
  ∀ i < extent, ∀ j < 8, base + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j

theorem image_after_word {m : Mem} {addr : Val} (loaded : ImageLoaded base calls m)
    (free : SeparateWord base addr) (value : Val) :
    ImageLoaded base calls (m.writeSize .q addr value) := by
  unfold ImageLoaded at *
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeN_outside m addr _ value 8 (free i (List.mem_range.mp hi)))

def atReg (r : GPR) (d : Val) : Ea := {base := some r, disp := d}
def saveSize (s : Cpu) (off : Val) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+off) s.regs.rcx, rip := s.rip + 8#64}

theorem save_size_path {i j : Site} (rel : Relocations base p calls) (start : Cursor base calls i s)
    (off : Val)
    (op : (instructions base p)[i.val]! = ⟨.mov .q (.mem (atReg .rsp off)) (.reg .rcx),8⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + 8#64 = BitVec.ofNat 64 offsets[j.val]!)
    (free : SeparateWord base (s.regs.rsp+off)) :
    Path base s [(s,⟨.mov .q (.mem (atReg .rsp off)) (.reg .rcx),8⟩)] (saveSize s off) ∧
    Cursor base calls j (saveSize s off) := by
  have effect : step ⟨.mov .q (.mem (atReg .rsp off)) (.reg .rcx),8⟩ s = saveSize s off := by
    rw [step_mov_mem_reg .q _ _ start.live rfl]
    simp [saveSize,Cpu.getReg,atReg,Ea.addr,Ea.offset,Regs.get]
  refine ⟨start.more rel op effect (.done _),start.live,?_,image_after_word start.image free _⟩
  change s.rip + 8#64 = _
  rw [start.pc,sitePC,BitVec.add_assoc,edge]; rfl

def headerSize (s : Cpu) := s.regs.rcx + 39#64
def headerStep (s : Cpu) : Cpu := {s with regs := {s.regs with rcx := headerSize s},rip := s.rip+4#64}
def headerReady (s : Cpu) := saveSize (headerStep s) 2344

def headerState (base : Val) (s : Cpu) :=
  selected (headerReady s) s.regs.r15 1 (sitePC base (if s.regs.r15 = 1#64 then 32 else 29))

def headerTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.lea .q .rcx (atReg .rcx 39),4⟩),
   (headerStep s,⟨.mov .q (.mem (atReg .rsp 2344)) (.reg .rcx),8⟩)] ++
    compareTrace (headerReady s) .r15 1 .e 11 4 2

theorem header_path (rel : Relocations base p calls) (start : Cursor base calls 25 s)
    (canon : ∀ i, canonical (sitePC base i) = true)
    (free : SeparateWord base (s.regs.rsp+2344#64)) :
    Path base s (headerTrace s) (headerState base s) ∧
    Cursor base calls (if s.regs.r15 = 1#64 then 32 else 29) (headerState base s) := by
  let a := headerStep s
  let b := headerReady s
  have ca : Cursor base calls 26 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have effect : step ⟨.lea .q .rcx (atReg .rcx 39),4⟩ s = a := by
    rw [step_lea .q _ _ start.live rfl]
    simp [a,headerStep,headerSize,atReg,Ea.offset,Regs.get,Regs.set,Value.writeView_q]
  have store := save_size_path (j := 27) rel ca 2344 rfl rfl free
  have prepare : Path base s [(s,⟨.lea .q .rcx (atReg .rcx 39),4⟩),
      (a,⟨.mov .q (.mem (atReg .rsp 2344)) (.reg .rcx),8⟩)] b :=
    start.more rel rfl effect store.1
  have cb : Cursor base calls 27 b := store.2
  unfold headerState
  by_cases ch : s.regs.r15 = 1#64
  · rw [if_pos ch]
    have test := compare_branch rel cb 28 32 .r15 1 .e 11 4 2 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true ch) rfl rfl (canon _)
    exact ⟨prepare.append test.1,test.2⟩
  · rw [if_neg ch]
    have test := compare_branch rel cb 28 29 .r15 1 .e 11 4 2 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false ch) rfl rfl (canon _)
    exact ⟨prepare.append test.1,test.2⟩

theorem header_result (base : Val) (s : Cpu) :
    let t := headerState base s
    t.regs.rcx = headerSize s ∧ t.regs.r15 = s.regs.r15 ∧ t.regs.r13 = s.regs.r13 ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem.readSize .q (s.regs.rsp+2344#64) = headerSize s ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp+2344#64) (headerSize s) := by
  exact ⟨rfl,rfl,rfl,rfl,read_write_word _ _ _,rfl⟩

end Discv5.PacketEncode.X86_64
