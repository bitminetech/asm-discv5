import Proofs.Discv5PacketEncodeX86_64Decode
import X86.Theorems

namespace Discv5.PacketEncode.X86_64
open X86
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

/-- A segment of the actual processor history, starting at an instruction boundary. -/
inductive Path (base : Val) : Cpu → List (Cpu × Instr) → Cpu → Prop where
  | done (s : Cpu) : Path base s [] s
  | more {s t : Cpu} {op : Instr} {tail : List (Cpu × Instr)} (i : Site)
      (live : s.ms = none) (fetched : fetch base s i = some op)
      (rest : Path base (step op s) tail t) :
      Path base s ((s,op) :: tail) t

variable {base : Val} {p : Children} {calls : CallWords} {s t : Cpu}

structure Cursor (base : Val) (calls : CallWords) (i : Site) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = sitePC base i
  image : ImageLoaded base calls s.mem

theorem Cursor.more {i : Site} {op : Instr} {tail : List (Cpu × Instr)} {u : Cpu}
    (h : Cursor base calls i s) (rel : Relocations base p calls)
    (code : (instructions base p)[i.val]! = op)
    (effect : step op s = u)
    (rest : Path base u tail t) :
    Path base s ((s,op) :: tail) t := by
  refine .more i h.live ?_ (effect.symm ▸ rest)
  rw [fetch_image rel h.image i h.pc, code]

def record0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax}, rip := s.rip + 3#64}
def record1 (s : Cpu) (off : Val) : Cpu :=
  {record0 s with regs := {(record0 s).regs with rsi := off}, rip := (record0 s).rip + 7#64}
def record2 (s : Cpu) (head off : Val) : Cpu :=
  {record1 s off with regs := {(record1 s off).regs with rsi := head + off + 200#64}, rip := (record1 s off).rip + 8#64}
def recordArgs (s : Cpu) (head off count : Val) : Cpu :=
  {record2 s head off with regs := {(record2 s head off).regs with rdx := count}, rip := (record2 s head off).rip + 7#64}

private def field (n : Val) : Ea := {base := some .rbx, disp := n}
private def indexed : Ea := {base := some .rbx, index := some .rsi, disp := 200}

def recordTrace (s : Cpu) (head off : Val) : List (Cpu × Instr) :=
  [(s, ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩),
   (record0 s, ⟨.mov .q (.reg .rsi) (.mem (field 208)), 7⟩),
   (record1 s off, ⟨.lea .q .rsi indexed, 8⟩),
   (record2 s head off, ⟨.mov .q (.reg .rdx) (.mem (field 216)), 7⟩)]

theorem record_path (rel : Relocations base p calls) (start : Cursor base calls 81 s)
    {head off count : Val} (header : s.regs.rbx = head)
    (offset : s.mem.readSize .q (head + 208#64) = off)
    (length : s.mem.readSize .q (head + 216#64) = count) :
    Path base s (recordTrace s head off) (recordArgs s head off count) ∧
    Cursor base calls 85 (recordArgs s head off count) := by
  let a := record0 s
  let b := record1 s off
  let c := record2 s head off
  have ca : Cursor base calls 82 a := by
    refine ⟨start.live, ?_, start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc, sitePC, BitVec.add_assoc]
    rfl
  have cb : Cursor base calls 83 b := by
    refine ⟨start.live, ?_, start.image⟩
    change a.rip + 7#64 = _
    rw [ca.pc, sitePC, BitVec.add_assoc]
    rfl
  have cc : Cursor base calls 84 c := by
    refine ⟨start.live, ?_, start.image⟩
    change b.rip + 8#64 = _
    rw [cb.pc, sitePC, BitVec.add_assoc]
    rfl
  have first : step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ s = a := by
    rw [step_mov_reg_reg .q .rdi .rax start.live]
    simp [a,record0,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  have second : step ⟨.mov .q (.reg .rsi) (.mem (field 208)), 7⟩ a = b := by
    rw [step_mov_reg_mem .q .rsi _ ca.live rfl]
    have addr : (field 208).addr a (a.rip + 7#64) = head + 208#64 := by
      simp [field,Ea.addr,Ea.offset,a,record0,header,Regs.get]
    rw [show BitVec.ofNat 64 7 = 7#64 from rfl,addr]
    simp [b,record1,a,record0,Value.writeView_q,offset,Regs.set]
  have third : step ⟨.lea .q .rsi indexed, 8⟩ b = c := by
    rw [step_lea .q .rsi indexed cb.live rfl]
    have addr : indexed.offset b (b.rip + 8#64) = head + off + 200#64 := by
      simp [indexed,Ea.offset,Scale.toVal,b,record1,record0,header,Regs.get]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl,addr]
    simp [c,b,record2,Value.writeView_q,Regs.set]
  have last : step ⟨.mov .q (.reg .rdx) (.mem (field 216)), 7⟩ c = recordArgs s head off count := by
    rw [step_mov_reg_mem .q .rdx _ cc.live rfl]
    have addr : (field 216).addr c (c.rip + 7#64) = head + 216#64 := by
      simp [field,Ea.addr,Ea.offset,c,record2,record1,record0,header,Regs.get]
    rw [show BitVec.ofNat 64 7 = 7#64 from rfl,addr]
    simp [recordArgs,c,record2,record1,record0,Value.writeView_q,length,Regs.set]
  constructor
  · exact start.more rel rfl first (ca.more rel rfl second
      (cb.more rel rfl third (cc.more rel rfl last (.done _))))
  · refine ⟨start.live, ?_, start.image⟩
    change c.rip + 7#64 = _
    rw [cc.pc, sitePC, BitVec.add_assoc]
    rfl

theorem record_abi (s : Cpu) (head off count : Val) :
    let t := recordArgs s head off count
    t.regs.rdi = s.regs.rax ∧ t.regs.rsi = head + off + 200#64 ∧
    t.regs.rdx = count ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
