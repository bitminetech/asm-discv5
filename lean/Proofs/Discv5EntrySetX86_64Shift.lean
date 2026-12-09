import Proofs.Discv5EntrySetX86_64InstallCopy
import X86.Effects

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.Copy.X86_64 (readBytes writeBytes readBytes_length writeBytes_frame)
open Discv5.ENRTextDecode.X86_64 (word_read_unchanged)

set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

theorem local_word_stable {m n : Mem} {addr : Address} {width : Nat}
    (same : ∀ i < width, m.read (addr+BitVec.ofNat 64 i) = n.read (addr+BitVec.ofNat 64 i)) :
    m.readN addr width = n.readN addr width := by
  induction width generalizing addr with
  | zero => rfl
  | succ width ih =>
    have head : m.read addr = n.read addr := by simpa using same 0 (by omega)
    unfold Mem.readN
    rw [head, ih (addr := addr+1)]
    intro i hi
    rw [BitVec.add_assoc,show (1 : Address) = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add]
    exact same (1+i) (by omega)

theorem workspace_not_link {s : Cpu} {off i j : Nat}
    (fit : off+8 ≤ 24) (hi : i<8) (hj : j<8) :
    frame s+BitVec.ofNat 64 off+BitVec.ofNat 64 i ≠ (stack s).base+BitVec.ofNat 64 j := by
  have base : frame s = (stack s).base+8#64 := by
    change s.regs.rsp-72#64 = s.regs.rsp-80#64+8#64
    rw [show 80#64 = 72#64+8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [base,BitVec.add_assoc,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  intro same
  have offsets := congrArg (fun a : Address => a - (stack s).base) same
  change (stack s).base + BitVec.ofNat 64 (8+(off+i)) - (stack s).base =
    (stack s).base + BitVec.ofNat 64 j - (stack s).base at offsets
  rw [BitVec.add_comm (stack s).base _, BitVec.add_sub_cancel,
    BitVec.add_comm (stack s).base _, BitVec.add_sub_cancel] at offsets
  have impossible := congrArg BitVec.toNat offsets
  change (8+(off+i))%2^64 = j%2^64 at impossible
  rw [Nat.mod_eq_of_lt (by omega : 8+(off+i)<2^64),Nat.mod_eq_of_lt (by omega : j<2^64)] at impossible
  omega

theorem workspace_after_copy {g : Grants} {s : Cpu} (entry : Entry g s) {m : Mem} (ret : Address)
    {dst : Address} {bytes : List (BitVec 8)} (located : Span (table s) dst bytes.length)
    {off : Nat} (fit : off+8 ≤ 24) :
    (writeBytes (m.writeN (stack s).base ret 8) dst bytes).readN (frame s+BitVec.ofNat 64 off) 8 =
      m.readN (frame s+BitVec.ofNat 64 off) 8 := by
  have copy : (writeBytes (m.writeN (stack s).base ret 8) dst bytes).readN (frame s+BitVec.ofNat 64 off) 8 =
      (m.writeN (stack s).base ret 8).readN (frame s+BitVec.ofNat 64 off) 8 := by
    apply local_word_stable
    intro i hi
    apply writeBytes_frame
    intro j hj same
    exact entry.stackApart (table s) (by simp) _ (workspace_span entry fit i hi) (same.symm ▸ located j hj)
  exact copy.trans (word_read_unchanged (fun i hi j hj => workspace_not_link (s:=s) fit hi hj))

def multipliedMem (base : Address) (s : Cpu) (value : Address) : Cpu :=
  let n := s.oracle.cursor
  let flags := Flags.mulFlags (Value.imulOverflow .q (s.mem.readSize .q (s.regs.rsp+8#64)) 96#64)
    (s.oracle.bits n) (s.oracle.bits (n+1)) (s.oracle.bits (n+2)) (s.oracle.bits (n+3)) s.flags
  let oracle := {s.oracle with cursor := n+4}
  {s with rip := sitePC base 47, regs := s.regs.set .rax value, flags, oracle}

theorem mult_memory {g : Grants} {s initial : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 46 s) {j : Nat} (top : s.mem.readSize .q (s.regs.rsp+8#64) = BitVec.ofNat 64 j)
    (fit : j < capacity) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 46,6,some (s.regs.rsp+8#64,8),none⟩]
      (multipliedMem initial.rip s (BitVec.ofNat 64 (j*slotSize))) := by
  apply retire_at entry cursor
  · change step ⟨.imulr .q .rax (.mem {base := some .rsp,disp := 8}) (some 96),6⟩ s = _
    rw [step_imulr .q .rax (.mem {base := some .rsp,disp := 8}) (some 96) cursor.live (by decide) rfl,
      cursor.pc,site_add initial.rip 46 47 6#64 (by decide)]
    simp only [Cpu.readOperand,Cpu.readMem,Regs.get,Value.trunc,
      show Size.mask .q = BitVec.allOnes 64 from rfl,BitVec.and_allOnes,Value.writeView_q,multipliedMem,
      Ea.addr,Ea.offset]
    simp only [Bool.false_eq_true, if_false, show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    rw [show (8 : Address) = 8#64 from rfl,show (96 : Address) = 96#64 from rfl,top,table_product j fit]
  · change (⟨s.rip,6,some (s.regs.rsp+0#64+8#64,8),none⟩ : Access) = _
    simp only [cursor.pc,BitVec.add_zero]

theorem previous_slot (s : Cpu) (j : Nat) (positive : 0 < j) :
    slotAddress s j - 96#64 = slotAddress s (j-1) := by
  have append : j*slotSize = (j-1)*slotSize+96 := by unfold slotSize; omega
  unfold slotAddress
  rw [append,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_sub_cancel]

def shiftSetup (initial s : Cpu) (j : Nat) : Cpu :=
  let a := multipliedMem initial.rip s (BitVec.ofNat 64 (j*slotSize))
  let b := movePC a .rdi (slotAddress initial j) (sitePC initial.rip 48)
  let c := movePC b .rsi (slotAddress initial (j-1)) (sitePC initial.rip 49)
  movePC c .rdx 96#64 (sitePC initial.rip 50)

theorem shift_setup {g : Grants} {s initial : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 46 s) {j : Nat} (positive : 0 < j) (fit : j < capacity)
    (top : s.mem.readSize .q (s.regs.rsp+8#64) = BitVec.ofNat 64 j)
    (rbx : s.regs.rbx = stateAddress initial) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 46,6,some (s.regs.rsp+8#64,8),none⟩,
       marked initial.rip 47,marked initial.rip 48,marked initial.rip 49]
      (shiftSetup initial s j) := by
  let a := multipliedMem initial.rip s (BitVec.ofNat 64 (j*slotSize))
  let b := movePC a .rdi (slotAddress initial j) (sitePC initial.rip 48)
  let c := movePC b .rsi (slotAddress initial (j-1)) (sitePC initial.rip 49)
  have fromA : Cursor initial.rip 47 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have fromB : Cursor initial.rip 48 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have fromC : Cursor initial.rip 49 c := ⟨cursor.loaded,cursor.live,rfl⟩
  let indexed : Ea := {base := some .rbx,index := some .rax,disp := 504}
  let previous : Ea := {base := some .rdi,disp := -96#64}
  have currentAddress : indexed.offset a (a.rip+8#64) = slotAddress initial j := by
    simp [indexed,Ea.offset,Scale.toVal,a,multipliedMem,Regs.get,Regs.set,slotAddress,entriesAddress,entriesOffset,rbx]
    rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (j*slotSize)),← BitVec.add_assoc]
  have previousAddress : previous.offset b (b.rip+4#64) = slotAddress initial (j-1) := by
    simp [previous,Ea.offset,b,movePC,Regs.get,Regs.set]
    change slotAddress initial j + (-96#64) = _
    rw [← BitVec.sub_eq_add_neg, previous_slot initial j positive]
  have first := mult_memory entry cursor top fit
  have second := lea_at (j:=48) entry fromA .rdi indexed 8 (slotAddress initial j) rfl rfl currentAddress (by decide)
  have third := lea_at (j:=49) entry fromB .rsi previous 4 (slotAddress initial (j-1)) rfl rfl previousAddress (by decide)
  have fourth := imm_at (j:=50) entry fromC .rdx 96 5 rfl (by decide)
  exact first.append (second.append (third.append fourth))

end Discv5.EntrySet.X86_64
