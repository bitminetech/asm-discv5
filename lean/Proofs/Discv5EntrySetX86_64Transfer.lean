import Proofs.Discv5EntrySetX86_64Frame

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Copy.X86_64 (readBytes writeBytes kept)

set_option maxRecDepth 6500
set_option maxHeartbeats 1900000

theorem linked_sp (s : Cpu) (base : Address) (i : Site) : (linked s base i).regs.rsp = s.regs.rsp-8#64 := rfl

theorem call_address {s initial : Cpu} (same : s.regs.rsp = frame initial) :
    s.regs.rsp-8#64 = (stack initial).base := by
  rw [same]
  unfold frame stack
  change initial.regs.rsp-72#64-8#64 = initial.regs.rsp-80#64
  rw [BitVec.sub_sub]
  rfl

theorem linked_frame {g : Grants} {s initial : Cpu} (entry : Entry g initial) (datum : DataFrame initial s.mem)
    (sp : s.regs.rsp = frame initial) (i : Site) : DataFrame initial (linked s initial.rip i).mem := by
  apply datum.store
  left
  intro j fit
  rw [call_address sp]
  exact offset_in (entry.readValid (stack initial) (by simp [readRegions])) (by change j<80; omega)

theorem transfer_entry {g : Grants} {s initial : Cpu} (entry : Entry g initial)
    (datum : DataFrame initial s.mem) (i next : Site) (sp : s.regs.rsp = frame initial)
    (ready : s.ms = none) (direction : s.flags.df = false)
    (ret : sitePC initial.rip i + 5#64 = sitePC initial.rip next)
    (src dst : Region) (srcValid : src.Valid) (dstValid : dst.Valid)
    (sourceGrant : ∀ a, src.Contains a → g.readable a)
    (args : s.regs.rsi = src.base ∧ s.regs.rdi = dst.base ∧ s.regs.rdx.toNat = src.size ∧ dst.size = src.size)
    (covered : ∀ a, dst.Contains a → (table initial).Contains a)
    (separate : src.Disjoint dst) :
    Discv5.Copy.X86_64.Entry g (linked s initial.rip i) := by
  let callee := linked s initial.rip i
  have frame := linked_frame entry datum sp i
  have sourceEq : Discv5.Copy.X86_64.source callee = src := by
    rcases args with ⟨base,_,size,_⟩
    change (⟨s.regs.rsi,s.regs.rdx.toNat⟩ : Region) = src
    rw [base,size]
  have destEq : Discv5.Copy.X86_64.destination callee = dst := by
    rcases args with ⟨_,base,size,other⟩
    change (⟨s.regs.rdi,s.regs.rdx.toNat⟩ : Region) = dst
    rw [base,size,← other]
  have stackEq : Discv5.Copy.X86_64.stack callee = piece (stack initial) 0 8 := by
    change (⟨s.regs.rsp-8#64,8⟩ : Region) = _
    rw [call_address sp]
    simp [piece,BitVec.add_zero]
  have stackBig := entry.readValid (stack initial) (by simp [readRegions])
  have stackSub {a : Address} (member : (Discv5.Copy.X86_64.stack callee).Contains a) : (stack initial).Contains a :=
    piece_subset stackBig (off:=0) (n:=8) (by change 8≤80; decide) (by change 0<80; decide) (stackEq ▸ member)
  have back : Discv5.Copy.X86_64.continuation callee = sitePC initial.rip next :=
    (linked_return s initial.rip i).trans ret
  have linkedCode : Discv5.Copy.X86_64.code callee = copyCode initial := rfl
  constructor
  · exact frame.copy entry
  · exact ready
  · exact direction
  · exact entry.textValid (copyCode initial) (by simp [codeRegions])
  · exact sourceEq.symm ▸ srcValid
  · exact destEq.symm ▸ dstValid
  · rw [stackEq]
    exact piece_valid stackBig (by change 8≤80; decide) (by change 0<80; decide)
  · rw [sourceEq,destEq]; exact separate
  · rw [linkedCode,destEq]
    exact fun a h w => entry.tableApart (copyCode initial) (by simp) _ (covered _ w) h
  · rw [destEq]
    exact fun a aStack aDst => entry.stackApart (table initial) (by simp) _ (stackSub aStack) (covered _ aDst)
  · rw [linked_sp,call_address sp]
    change (initial.regs.rsp-80#64).toNat % 16 = 8
    rw [BitVec.toNat_sub_of_le (show 80 ≤ initial.regs.rsp.toNat from entry.stackLower)]
    change (initial.regs.rsp.toNat-80)%16 = 8
    have aligned := entry.stackAligned
    have low := entry.stackLower
    omega
  · rw [back]
    exact canonical_site entry next
  · rw [back,linkedCode]
    exact fun text => entry.textSeparate _ (site_inside entry next) text
  · rw [back]
    exact (entry.textGranted (callerCode initial) (by simp [codeRegions]) _ (site_inside entry next)).1
  · rw [linkedCode]
    exact fun a hit => (entry.textGranted (copyCode initial) (by simp [codeRegions]) a hit).1
  · rw [sourceEq]
    exact sourceGrant
  · exact fun a hit => entry.readGranted (stack initial) (by simp [readRegions]) a (stackSub hit)
  · rw [destEq]
    exact fun a hit => entry.writeGranted (table initial) (by simp [writeRegions]) a (covered _ hit)

theorem readBytes_before_call {g : Grants} {s initial : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = frame initial) (i : Site) (src : Region)
    (valid : src.Valid) (separation : (stack initial).Disjoint src) :
    readBytes (linked s initial.rip i).mem src.base src.size = readBytes s.mem src.base src.size := by
  have same (j : Nat) (fit : j < src.size) :
      (linked s initial.rip i).mem.read (src.base+BitVec.ofNat 64 j) =
        s.mem.read (src.base+BitVec.ofNat 64 j) := by
    change (s.mem.writeN (s.regs.rsp-8#64) _ 8).read (src.base+BitVec.ofNat 64 j) = _
    rw [call_address sp,writeN_outside]
    intro k hk equality
    have inside := offset_in (entry.readValid (stack initial) (by simp [readRegions])) (by change k < 80; omega)
    exact separation _ inside (equality ▸ offset_in valid fit)
  have stable (m n : Mem) (p : Address) (width : Nat)
      (same : ∀ j < width, m.read (p+BitVec.ofNat 64 j) = n.read (p+BitVec.ofNat 64 j)) :
      readBytes m p width = readBytes n p width := by
    induction width generalizing p with
    | zero => rfl
    | succ width ih =>
      have first : m.read p = n.read p := by simpa using same 0 (by omega)
      change m.read p :: readBytes m (p+1#64) width = n.read p :: readBytes n (p+1#64) width
      rw [first, ih (p+1#64)]
      intro j hj
      rw [BitVec.add_assoc,show 1#64 = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add]
      exact same (1+j) (by omega)
  exact stable _ _ _ _ same

theorem copy_kept {s t : Cpu} (frame : kept t = kept s) (r : GPR)
    (rax : r ≠ .rax) (rcx : r ≠ .rcx) (rdi : r ≠ .rdi) (rsi : r ≠ .rsi) (rsp : r ≠ .rsp) :
    t.regs.get r = s.regs.get r := by
  have agreement := congrArg (fun a : Cpu => a.regs.get r) frame
  cases r <;> simp_all [kept,Regs.get]

theorem transfer {g : Grants} {s initial : Cpu} (entry : Entry g initial) (checked : CheckedCopy)
    (datum : DataFrame initial s.mem) {i next : Site} (site : CopySite i)
    (pc : s.rip = sitePC initial.rip i) (sp : s.regs.rsp = frame initial)
    (ready : s.ms = none) (direction : s.flags.df = false)
    (ret : sitePC initial.rip i + 5#64 = sitePC initial.rip next)
    (src dst : Region) (srcValid : src.Valid) (dstValid : dst.Valid)
    (sourceGrant : ∀ a, src.Contains a → g.readable a)
    (args : s.regs.rsi = src.base ∧ s.regs.rdi = dst.base ∧ s.regs.rdx.toNat = src.size ∧ dst.size = src.size)
    (covered : ∀ a, dst.Contains a → (table initial).Contains a)
    (separate : src.Disjoint dst) (stackSeparate : (stack initial).Disjoint src) :
    ∃ t copied, Replay initial.rip (continuation initial) s
      (.caller ⟨sitePC initial.rip i,5,none,some ((stack initial).base,8)⟩ :: copied.map Event.copy) t ∧
      t.rip = sitePC initial.rip next ∧ t.ms = none ∧ t.regs.rsp = frame initial ∧
      t.mem = writeBytes (s.mem.writeN (stack initial).base (sitePC initial.rip next) 8)
        dst.base (readBytes s.mem src.base src.size) ∧ DataFrame initial t.mem ∧
      t.flags = s.flags ∧
      copied = Discv5.Copy.X86_64.callTrace (copyTarget initial.rip) dst.base src.base (stack initial).base src.size ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → r ≠ .rsp → t.regs.get r = s.regs.get r) := by
  have loan := transfer_entry entry datum i next sp ready direction ret src dst srcValid dstValid sourceGrant args covered separate
  obtain ⟨t,copied,run,pcT,liveT,stackT,memory,keep,trace⟩ :=
    call_copy checked entry ⟨datum.caller entry,ready,pc⟩ site loan
  have separateRead := readBytes_before_call entry sp i src srcValid stackSeparate
  obtain ⟨source,dest,length,dstSize⟩ := args
  rw [source,dest,length,separateRead] at memory
  have linkMemory : (linked s initial.rip i).mem =
      s.mem.writeN (stack initial).base (sitePC initial.rip next) 8 := by
    unfold linked
    rw [call_address sp,ret]
  rw [linkMemory] at memory
  have frameAfter := (linked_frame entry datum sp i).copyWrite dst.base (readBytes s.mem src.base src.size) (by
    intro j hj
    rw [Discv5.Copy.X86_64.readBytes_length,← dstSize] at hj
    exact covered _ (offset_in dstValid hj))
  rw [linkMemory] at frameAfter
  rw [call_address sp] at run
  have flags : (kept t).flags = (kept (linked s initial.rip i)).flags := congrArg Cpu.flags keep
  refine ⟨t,copied,run,pcT.trans ret,liveT,stackT.trans sp,memory,memory.symm ▸ frameAfter,
    flags,?_,?_⟩
  · rwa [call_address sp,source,dest,length] at trace
  · intro r ra rc rd rs rp
    have agreement := copy_kept keep r ra rc rd rs rp
    change t.regs.get r = (s.regs.set .rsp (s.regs.rsp-8#64)).get r at agreement
    rwa [Regs.get_set_ne _ _ _ _ (Ne.symm rp)] at agreement

end Discv5.EntrySet.X86_64
