import Proofs.Discv5EntrySetX86_64Install
import Proofs.Discv5ENRTextDecodeX86_64

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (readBytes writeBytes)
open Discv5.Bucket.X86_64 (offset_in)

set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

def writeIndex (key : Bool) : Nat := if key then keyOffset else valueOffset
def inputRegion (s : Cpu) (key : Bool) : Region := if key then keyLoan s else valueLoan s
def inputPtr (key : Bool) : GPR := if key then .rbp else .r13
def inputLength (key : Bool) : GPR := if key then .r12 else .r14
def payloadFirst (key : Bool) : Site := if key then 61 else 66
def payloadSecond (key : Bool) : Site := if key then 62 else 67
def payloadThird (key : Bool) : Site := if key then 63 else 68
def payloadCall (key : Bool) : Site := if key then 64 else 69
def payloadNext (key : Bool) : Site := if key then 65 else 70

def payloadSetup (base : Address) (s : Cpu) (key : Bool) :=
  let a := movePC s .rdi (s.regs.rax+BitVec.ofNat 64 (writeIndex key)) (sitePC base (payloadSecond key))
  let b := movePC a .rsi (s.regs.get (inputPtr key)) (sitePC base (payloadThird key))
  movePC b .rdx (s.regs.get (inputLength key)) (sitePC base (payloadCall key))

theorem payload_setup {g : Grants} {s initial : Cpu} (entry : Entry g initial) (key : Bool)
    (cursor : Cursor initial.rip (payloadFirst key) s) :
    Replay initial.rip (continuation initial) s
      ([payloadFirst key,payloadSecond key,payloadThird key].map (marked initial.rip))
      (payloadSetup initial.rip s key) := by
  let base := initial.rip
  let a := movePC s .rdi (s.regs.rax+BitVec.ofNat 64 (writeIndex key)) (sitePC base (payloadSecond key))
  let b := movePC a .rsi (s.regs.get (inputPtr key)) (sitePC base (payloadThird key))
  let address : Ea := {base := some .rax,disp := BitVec.ofNat 64 (writeIndex key)}
  have firstOp : instructionAt (payloadFirst key) = ⟨.lea .q .rdi address,4⟩ := by cases key <;> rfl
  have secondOp : instructionAt (payloadSecond key) = ⟨.mov .q (.reg .rsi) (.reg (inputPtr key)),3⟩ := by cases key <;> rfl
  have thirdOp : instructionAt (payloadThird key) = ⟨.mov .q (.reg .rdx) (.reg (inputLength key)),3⟩ := by cases key <;> rfl
  have step₁ : BitVec.ofNat 64 offsets[(payloadFirst key).val]!+BitVec.ofNat 64 4 =
      BitVec.ofNat 64 offsets[(payloadSecond key).val]! := by cases key <;> decide
  have step₂ : BitVec.ofNat 64 offsets[(payloadSecond key).val]!+BitVec.ofNat 64 3 =
      BitVec.ofNat 64 offsets[(payloadThird key).val]! := by cases key <;> decide
  have step₃ : BitVec.ofNat 64 offsets[(payloadThird key).val]!+BitVec.ofNat 64 3 =
      BitVec.ofNat 64 offsets[(payloadCall key).val]! := by cases key <;> decide
  have measured : address.offset s (s.rip+BitVec.ofNat 64 4) = s.regs.rax+BitVec.ofNat 64 (writeIndex key) := by
    simp [address,Ea.offset,Regs.get]
  have first := lea_at (j:=payloadSecond key) entry cursor .rdi address 4 _ firstOp rfl measured step₁
  have ca : Cursor base (payloadSecond key) a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor base (payloadThird key) b := ⟨cursor.loaded,cursor.live,rfl⟩
  have second := move_at (j:=payloadThird key) entry ca .rsi (inputPtr key) 3 secondOp step₂
  have third := move_at (j:=payloadCall key) entry cb .rdx (inputLength key) 3 thirdOp step₃
  have adjusted : a.regs.get (inputPtr key) = s.regs.get (inputPtr key) := by cases key <;> rfl
  have keptLength : b.regs.get (inputLength key) = s.regs.get (inputLength key) := by cases key <;> rfl
  rw [adjusted] at second
  rw [keptLength] at third
  exact first.append (second.append third)

def sampleWrite (initial : Cpu) (m : Mem) (i : Nat) (key : Bool) : Mem :=
  let ret := sitePC initial.rip (payloadNext key)
  let src := inputRegion initial key
  writeBytes (m.writeN (stack initial).base ret 8) (slotAddress initial i + BitVec.ofNat 64 (writeIndex key))
    (readBytes m src.base src.size)

theorem payload_copy {g : Grants} {s initial : Cpu} (entry : Entry g initial) (checked : CheckedCopy)
    (datum : DataFrame initial s.mem) (key : Bool)
    (cursor : Cursor initial.rip (payloadFirst key) s) (args : LiveArguments initial s) (direction : s.flags.df = false)
    {i : Nat} (fit : i < capacity) (slot : s.regs.rax = slotAddress initial i) :
    ∃ t trace, Replay initial.rip (continuation initial) s
      (([payloadFirst key,payloadSecond key,payloadThird key].map (marked initial.rip)) ++
        .caller ⟨sitePC initial.rip (payloadCall key),5,none,some ((stack initial).base,8)⟩ :: trace.map Event.copy) t ∧
      t.rip = sitePC initial.rip (payloadNext key) ∧ t.ms = none ∧ t.mem = sampleWrite initial s.mem i key ∧
      DataFrame initial t.mem ∧ LiveArguments initial t ∧ t.flags = s.flags ∧
      trace = Discv5.Copy.X86_64.callTrace (copyTarget initial.rip)
        (slotAddress initial i+BitVec.ofNat 64 (writeIndex key)) (inputRegion initial key).base
        (stack initial).base (inputRegion initial key).size := by
  let u := payloadSetup initial.rip s key
  let src := inputRegion initial key
  let dst := slotPiece initial i (writeIndex key) src.size
  have permitted : src ∈ readRegions initial := by cases key <;> simp [src,inputRegion,readRegions]
  have sourceValid := entry.readValid src permitted
  have width : writeIndex key + src.size ≤ slotSize := by
    cases key
    · have fits := entry.values
      change valueLength initial ≤ 64 at fits
      change 24+valueLength initial ≤ 96
      omega
    · have fits := entry.keys.2
      change keyLength initial ≤ 16 at fits
      change 8+keyLength initial ≤ 96
      omega
  have start : writeIndex key < slotSize := by cases key <;> decide
  have destinationValid := slot_valid entry fit width start
  have covered := slot_subset entry fit width start
  have destBase : dst.base = slotAddress initial i+BitVec.ofNat 64 (writeIndex key) := slot_base_eq _ _ _ _
  have call : CopySite (payloadCall key) := by
    cases key
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have ret : sitePC initial.rip (payloadCall key) + 5#64 = sitePC initial.rip (payloadNext key) := by
    cases key
    · exact site_add initial.rip 69 70 5#64 (by decide)
    · exact site_add initial.rip 64 65 5#64 (by decide)
  have registers : u.regs.rsi = src.base ∧ u.regs.rdi = dst.base ∧
      u.regs.rdx.toNat = src.size ∧ dst.size = src.size := by
    refine ⟨?_,?_,?_,rfl⟩
    · cases key
      · exact args.value
      · exact args.key
    · change s.regs.rax + BitVec.ofNat 64 (writeIndex key) = _
      rw [slot,destBase]
    · cases key
      · exact congrArg BitVec.toNat args.valLen
      · exact congrArg BitVec.toNat args.keyLen
  have separated : src.Disjoint dst := by
    intro a fromSource toDest
    have known : src ∈ [returnSlot initial,keyLoan initial,valueLoan initial,callerCode initial,copyCode initial] :=
      by cases key <;> simp [src,inputRegion]
    exact entry.tableApart src known a (covered _ toDest) fromSource
  have safeStack : (stack initial).Disjoint src :=
    entry.stackApart src (by cases key <;> simp [src,inputRegion])
  have before := payload_setup entry key cursor
  have uPC : u.rip = sitePC initial.rip (payloadCall key) := rfl
  obtain ⟨t,trace,called,tPC,live,sp,memory,map,flags,traced,preserved⟩ :=
    transfer (s := u) entry checked datum call uPC args.sp cursor.live direction ret src dst sourceValid destinationValid
      (entry.readGranted src permitted) registers covered separated safeStack
  have result : LiveArguments initial t :=
    ⟨sp,(preserved .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.state,
      (preserved .rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.key,
      (preserved .r12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.keyLen,
      (preserved .r13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.value,
      (preserved .r14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.valLen⟩
  rw [destBase] at memory traced
  exact ⟨t,trace,before.append called,tPC,live,memory,map,result,flags,traced⟩

end Discv5.EntrySet.X86_64
