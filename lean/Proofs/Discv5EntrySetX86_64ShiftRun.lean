import Proofs.Discv5EntrySetX86_64Count

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word)
open Discv5.Copy.X86_64 (readBytes readBytes_length)

set_option maxHeartbeats 800000
set_option maxRecDepth 6000

theorem slots_disjoint {g : Grants} {initial : Cpu} (entry : Entry g initial)
    {a b : Nat} (fa : a < capacity) (fb : b < capacity) (ordered : a < b) :
    (slotPiece initial a 0 slotSize).Disjoint (slotPiece initial b 0 slotSize) := by
  have va := entry.readValid (table initial) (by simp [readRegions])
  have ba (n : Nat) (fit : n < capacity) :
      (slotPiece initial n 0 slotSize).base.toNat = (table initial).base.toNat+8+n*slotSize := by
    have span := slot_extent (s:=initial) (off:=0) (n:=slotSize) fit (by simp)
    have positive : 0 < slotSize := by decide
    have bound := va
    change (table initial).base.toNat + (table initial).size ≤ 2^64 at bound
    have offsetFit : 8+n*slotSize+0 < 2^64 := by omega
    unfold slotPiece piece
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt offsetFit]
    rw [Nat.mod_eq_of_lt (by omega : (table initial).base.toNat+(8+n*slotSize+0) < 2^64)]
    omega
  intro x hx hy
  change (slotPiece initial a 0 slotSize).base.toNat ≤ x.toNat ∧
    x.toNat < (slotPiece initial a 0 slotSize).base.toNat+slotSize at hx
  change (slotPiece initial b 0 slotSize).base.toNat ≤ x.toNat ∧
    x.toNat < (slotPiece initial b 0 slotSize).base.toNat+slotSize at hy
  rw [ba _ fa] at hx
  rw [ba _ fb] at hy
  unfold slotSize at hx hy
  omega

def shiftCopyEvents (initial : Cpu) (j : Nat) : List Event :=
  [.caller ⟨sitePC initial.rip 46,6,some (frame initial+8#64,8),none⟩,
    marked initial.rip 47,marked initial.rip 48,marked initial.rip 49,
    .caller ⟨sitePC initial.rip 50,5,none,some ((stack initial).base,8)⟩] ++
    (Discv5.Copy.X86_64.callTrace (copyTarget initial.rip) (slotAddress initial j)
      (slotAddress initial (j-1)) (stack initial).base slotSize).map Event.copy

theorem copy_slot {g : Grants} {initial s : Cpu} (entry : Entry g initial) (checked : CheckedCopy)
    (cursor : Cursor initial.rip 46 s) (datum : DataFrame initial s.mem)
    (args : LiveArguments initial s) (direction : s.flags.df = false)
    {j : Nat} (positive : 0 < j) (fit : j < capacity)
    (top : s.mem.readSize .q (s.regs.rsp+8#64) = BitVec.ofNat 64 j) :
    ∃ t, Replay initial.rip (continuation initial) s (shiftCopyEvents initial j) t ∧
      t.rip = sitePC initial.rip 51 ∧ t.ms = none ∧ LiveArguments initial t ∧ DataFrame initial t.mem ∧
      t.regs.r15 = s.regs.r15 ∧ t.flags.df = false ∧
      t.mem = Discv5.Copy.X86_64.writeBytes (s.mem.writeN (stack initial).base (sitePC initial.rip 51) 8)
        (slotAddress initial j) (readBytes s.mem (slotAddress initial (j-1)) slotSize) := by
  let u := shiftSetup initial s j
  let src := slotPiece initial (j-1) 0 slotSize
  let dst := slotPiece initial j 0 slotSize
  have prev : j-1 < capacity := by omega
  have bounds : 0 + slotSize ≤ slotSize := by simp
  have first : 0 < slotSize := by decide
  have srcValid := slot_valid entry prev bounds first
  have dstValid := slot_valid entry fit bounds first
  have subSrc := slot_subset entry prev bounds first
  have subDst := slot_subset entry fit bounds first
  have available : ∀ a, src.Contains a → g.readable a :=
    fun a h => entry.readGranted (table initial) (by simp [readRegions]) a (subSrc _ h)
  have separated : src.Disjoint dst := slots_disjoint entry prev fit (by omega)
  have safeStack : (stack initial).Disjoint src :=
    fun a hs hc => entry.stackApart (table initial) (by simp) a hs (subSrc _ hc)
  have source : src.base = slotAddress initial (j-1) := by
    change (slotPiece initial (j-1) 0 slotSize).base = _
    rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  have dest : dst.base = slotAddress initial j := by
    change (slotPiece initial j 0 slotSize).base = _
    rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  have registers : u.regs.rsi = src.base ∧ u.regs.rdi = dst.base ∧ u.regs.rdx.toNat = src.size ∧ dst.size = src.size :=
    ⟨source.symm,dest.symm,rfl,rfl⟩
  have before := shift_setup entry cursor positive fit top args.state
  have pc : u.rip = sitePC initial.rip 50 := rfl
  have returned := site_add initial.rip 50 51 5#64 (by decide)
  obtain ⟨t,trace,call,tpc,tlive,sp,mem,finalDatum,flags,observed,kept⟩ :=
    transfer (s:=u) entry checked datum (Or.inl rfl) pc args.sp cursor.live direction returned src dst
      srcValid dstValid available registers subDst separated safeStack
  rw [dest,source] at mem
  have arguments : LiveArguments initial t :=
    ⟨sp,(kept .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.state,
      (kept .rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.key,
      (kept .r12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.keyLen,
      (kept .r13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.value,
      (kept .r14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.valLen⟩
  have limit : t.regs.r15 = s.regs.r15 := kept .r15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have dir : t.flags.df = false := by
    rw [flags]
    exact direction
  have path := before.append call
  rw [observed,args.sp,dest,source] at path
  exact ⟨t,path,tpc,tlive,arguments,finalDatum,limit,dir,mem⟩


def shiftGateEvents (s : Cpu) : List Event :=
  [.caller ⟨sitePC s.rip 44,5,some (frame s+8#64,8),none⟩,marked s.rip 45]

def shiftNextEvents (s : Cpu) (j : Nat) : List Event :=
  shiftGateEvents s ++ shiftCopyEvents s j ++
    [.caller ⟨sitePC s.rip 51,5,some (frame s+8#64,8),some (frame s+8#64,8)⟩,
      marked s.rip 52]

def shiftedOnce (s : Cpu) (m : Mem) (j : Nat) : Mem :=
  let copied := Discv5.Copy.X86_64.writeBytes (m.writeN (stack s).base (sitePC s.rip 51) 8)
    (slotAddress s j) (readBytes m (slotAddress s (j-1)) slotSize)
  copied.writeN (frame s+8#64) (BitVec.ofNat 64 (j-1)) 8

structure ShiftCursor (initial s : Cpu) (i j : Nat) : Prop where
  atGate : Cursor initial.rip 44 s
  frame : DataFrame initial s.mem
  arguments : LiveArguments initial s
  index : s.regs.r15 = BitVec.ofNat 64 i
  top : s.mem.readSize .q (s.regs.rsp+8#64) = BitVec.ofNat 64 j
  direction : s.flags.df = false

theorem shift_once {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (checked : CheckedCopy) {i j : Nat} (cursor : ShiftCursor initial s i j)
    (stepNeeded : i < j) (fit : j < capacity) :
    ∃ t, Replay initial.rip (continuation initial) s (shiftNextEvents initial j) t ∧
      ShiftCursor initial t i (j-1) ∧ t.mem = shiftedOnce initial s.mem j := by
  let a := shiftSelect initial.rip s
  have decision : ¬s.mem.readSize .q (s.regs.rsp+8#64) ≤ s.regs.r15 := by
    rw [cursor.top,cursor.index]
    change ¬j%2^64 ≤ i%2^64
    have cap : capacity = 16 := rfl
    rw [Nat.mod_eq_of_lt (by omega : j<2^64),Nat.mod_eq_of_lt (by omega : i<2^64)]
    omega
  have apc : a.rip = sitePC initial.rip 46 := by
    change sitePC initial.rip (if s.mem.readSize .q (s.regs.rsp+8#64) ≤ s.regs.r15 then 53 else 46) = _
    rw [if_neg decision]
  have next : Cursor initial.rip 46 a := ⟨cursor.atGate.loaded,cursor.atGate.live,apc⟩
  have aargs : LiveArguments initial a := by
    rcases cursor.arguments with ⟨sp, state, key, keyLen, value, valLen⟩
    exact ⟨sp, state, key, keyLen, value, valLen⟩
  have gate := shift_gate entry cursor.atGate
  obtain ⟨b,copied,bpc,blive,bargs,bdata,idx,bdir,mem⟩ :=
    copy_slot (s:=a) entry checked next cursor.frame aargs cursor.direction (by omega) fit cursor.top
  have cb : Cursor initial.rip 51 b := ⟨bdata.caller entry,blive,bpc⟩
  let c := stackArithmetic b initial.rip 52 8#64 false
  have dec := stack_arithmetic (j:=52) entry cb false 8#64 5 rfl (by decide)
  have workspace : Span (stack initial) (b.regs.rsp+8#64) 8 := by
    rw [bargs.sp]
    exact workspace_span entry (off:=8) (width:=8) (by decide)
  have cdata : DataFrame initial c.mem := bdata.store _ _ 8 (.inl workspace)
  have cc : Cursor initial.rip 52 c := ⟨cdata.caller entry,blive,rfl⟩
  have jump := jump_at (j:=44) entry cc (-42#64) rfl (by decide)
  let t := c.setRip (sitePC initial.rip 44)
  have span : Span (table initial) (slotAddress initial j) (readBytes s.mem (slotAddress initial (j-1)) slotSize).length := by
    rw [readBytes_length]
    have valid := slot_valid entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
    have cover := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
    intro n hn
    apply cover
    have base : (slotPiece initial j 0 slotSize).base = slotAddress initial j := by
      rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rw [← base]
    exact offset_in valid hn
  have counter : b.mem.readSize .q (b.regs.rsp+8#64) = BitVec.ofNat 64 j := by
    rw [bargs.sp,mem]
    exact (workspace_after_copy entry (sitePC initial.rip 51) span (off:=8) (by decide)).trans
      (by rw [← cursor.arguments.sp]; exact cursor.top)
  have reduced : BitVec.ofNat 64 j - 1#64 = BitVec.ofNat 64 (j-1) := by
    have count : j = (j-1)+1 := by omega
    conv => lhs; rw [count,BitVec.ofNat_add]
    rw [BitVec.add_sub_cancel]
  have terminal : t.mem = shiftedOnce initial s.mem j := by
    change b.mem.writeN (b.regs.rsp+8#64) (b.mem.readSize .q (b.regs.rsp+8#64)-1#64) 8 = _
    rw [counter,reduced,bargs.sp,mem]
    rfl
  have ptr : t.regs.rsp = b.regs.rsp := rfl
  have newTop : t.mem.readSize .q (t.regs.rsp+8#64) = BitVec.ofNat 64 (j-1) := by
    change (b.mem.writeSize .q (b.regs.rsp+8#64) (b.mem.readSize .q (b.regs.rsp+8#64)-1#64)).readSize .q
      (b.regs.rsp+8#64) = _
    rw [read_write_word,counter,reduced]
  have path := gate.append (copied.append (dec.append jump))
  rw [cursor.arguments.sp,bargs.sp] at path
  have targs : LiveArguments initial t := by
    rcases bargs with ⟨sp, state, key, keyLen, value, valLen⟩
    exact ⟨sp, state, key, keyLen, value, valLen⟩
  refine ⟨t,?_,⟨⟨cdata.caller entry,blive,rfl⟩,cdata,targs,idx.trans cursor.index,newTop,bdir⟩,terminal⟩
  simpa only [shiftNextEvents,shiftGateEvents,List.append_assoc] using path


def shiftEvents (s : Cpu) (j : Nat) : Nat → List Event
  | 0 => shiftGateEvents s
  | n+1 => shiftNextEvents s j ++ shiftEvents s (j-1) n

def shifted (s : Cpu) (m : Mem) (j : Nat) : Nat → Mem
  | 0 => m
  | n+1 => shifted s (shiftedOnce s m j) (j-1) n

theorem shift_all {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (checked : CheckedCopy) {i j : Nat} (cursor : ShiftCursor initial s i j)
    (ordered : i ≤ j) (fit : j < capacity) (n : Nat) (fuel : n = j-i) :
    ∃ t, Replay initial.rip (continuation initial) s (shiftEvents initial j n) t ∧
      Cursor initial.rip 53 t ∧ LiveArguments initial t ∧ DataFrame initial t.mem ∧
      t.regs.r15 = BitVec.ofNat 64 i ∧ t.flags.df = false ∧ t.mem = shifted initial s.mem j n := by
  induction n generalizing s j with
  | zero =>
    have matched : j = i := by omega
    have stop : s.mem.readSize .q (s.regs.rsp+8#64) ≤ s.regs.r15 := by
      rw [cursor.top,cursor.index,matched]
      exact Nat.le_refl _
    let t := shiftSelect initial.rip s
    have pc : t.rip = sitePC initial.rip 53 := by
      change sitePC initial.rip (if s.mem.readSize .q (s.regs.rsp+8#64) ≤ s.regs.r15 then 53 else 46) = _
      rw [if_pos stop]
    have path := shift_gate entry cursor.atGate
    rw [cursor.arguments.sp] at path
    have targs : LiveArguments initial t := by
      rcases cursor.arguments with ⟨sp, state, key, keyLen, value, valLen⟩
      exact ⟨sp, state, key, keyLen, value, valLen⟩
    exact ⟨t,path,⟨cursor.atGate.loaded,cursor.atGate.live,pc⟩,targs,
      cursor.frame,cursor.index,cursor.direction,rfl⟩
  | succ n ih =>
    obtain ⟨u,head,ready,umem⟩ := shift_once entry checked cursor (by omega) fit
    obtain ⟨t,tail,done,args,data,idx,dir,mem⟩ := ih ready (by omega) (by omega) (by omega)
    rw [umem] at mem
    exact ⟨t,head.append tail,done,args,data,idx,dir,mem⟩

end Discv5.EntrySet.X86_64
