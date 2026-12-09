import Proofs.Discv5EntrySetX86_64KeyLoop
import Proofs.Discv5EntrySetX86_64TableStep

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 7000
set_option maxHeartbeats 2500000

private theorem byteList_at (m : Mem) (base : Address) (n i : Nat) (inside : i < n) :
    (byteList m base n)[i]'(by simpa [byteList] using inside) =
      UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)) := by
  simp [byteList, List.getElem_range]

structure TableInput (initial : Cpu) (m : Mem) where
  expected : List Discv5.EntrySet.Entry
  length : expected.length = count initial
  actual : ∀ i (hi : i < expected.length), expected[i] = readSlot initial m i
  valid : ∀ e ∈ expected, e.Valid
  inputRead : ∀ i < keyLength initial, m.read ((keyLoan initial).base+BitVec.ofNat 64 i) =
    initial.mem.read ((keyLoan initial).base+BitVec.ofNat 64 i)

structure TableCursor {initial : Cpu} {m : Mem} (data : TableInput initial m) (s : Cpu) (i : Nat) : Prop where
  cursor : Cursor initial.rip 15 s
  memory : s.mem = m
  state : s.regs.rbx = stateAddress initial
  frame : s.regs.rsp = frame initial
  index : s.regs.r15 = BitVec.ofNat 64 i
  available : s.mem.readSize .q s.regs.rsp = BitVec.ofNat 64 (count initial)
  key : s.regs.rbp = (keyLoan initial).base
  keySize : s.regs.r12 = BitVec.ofNat 64 (keyLength initial)

private def tableExit (same : Bool) (index total : Nat) : Site :=
  if same then 56 else if index = total then 37 else 40

def scanRetirement (initial : Cpu) (key : List UInt8) (i : Nat) : List Discv5.EntrySet.Entry → List Event
  | [] => [.caller ⟨sitePC initial.rip 15,4,some (frame initial,8),none⟩,marked initial.rip 16]
  | e :: suffix =>
    let addr := slotAddress initial i
    [.caller ⟨sitePC initial.rip 15,4,some (frame initial,8),none⟩,marked initial.rip 16,
      marked initial.rip 17,marked initial.rip 18,.caller ⟨sitePC initial.rip 19,4,some (addr,1),none⟩,
      marked initial.rip 20,marked initial.rip 21] ++
      keyRetirement initial.rip (addr+8#64) (keyLoan initial).base e.key key 0 (min e.key.length key.length) ++
      (if keyScan e.key key = .lt then [marked initial.rip 35,marked initial.rip 36] ++
        scanRetirement initial key (i+1) suffix else [])

private theorem key_of_slot {g : Grants} {initial : Cpu} {m : Mem} (entry : Entry g initial)
    (data : TableInput initial m) (i : Nat) (hi : i < data.expected.length) :
    ∃ k : KeyInput m, k.old = data.expected[i].key ∧ k.new = (input initial).key ∧
      k.oldBase = slotAddress initial i + 8#64 ∧ k.newBase = (keyLoan initial).base := by
  let old := (readSlot initial m i).key
  let new := (input initial).key
  have oldEq : data.expected[i].key = old := congrArg Discv5.EntrySet.Entry.key (data.actual i hi)
  have oldFit : old.length ≤ 16 := oldEq ▸ (data.valid data.expected[i] (List.getElem_mem hi)).2.1
  have newFit : new.length ≤ 16 := by simpa [new,input,byteList,keyLoan,keyCapacity] using entry.keys.2
  refine ⟨⟨old,new,slotAddress initial i+8#64,(keyLoan initial).base,oldFit,newFit,?_,?_⟩,
    oldEq.symm,rfl,rfl,rfl⟩
  · intro j hit
    have bound : j < (slotByte initial m i 0).toNat := by simpa [old,readSlot,byteList] using hit
    have oldByte := byteList_at m (slotAddress initial i+8#64) (slotByte initial m i 0).toNat j bound
    change old[j] = _ at oldByte
    rw [oldByte]
  · intro j hit
    have bound : j < keyLength initial := by simpa [new,input,byteList,keyLoan] using hit
    have newByte := byteList_at initial.mem (keyLoan initial).base (keyLength initial) j bound
    change new[j] = _ at newByte
    rw [newByte,data.inputRead j bound]

private theorem address_of_slot {initial s : Cpu} {m : Mem} {data : TableInput initial m} {i : Nat}
    (ready : TableCursor data s i) (hi : i < data.expected.length)
    (keys : KeyInput m) (old : keys.old = data.expected[i].key) (fresh : keys.new = (input initial).key)
    (oldBase : keys.oldBase = slotAddress initial i+8#64) (newBase : keys.newBase = (keyLoan initial).base) :
    KeyCursor keys (openSlot initial s i) 0 := by
  refine ⟨oldBase.symm,?_,?_,?_,rfl,ready.memory⟩
  · change s.regs.rbp = _
    rw [ready.key,newBase]
  · change (s.mem.read (slotAddress initial i)).zeroExtend 64 = _
    rw [old,data.actual i hi,ready.memory]
    simp only [readSlot,byteList,List.length_map,List.length_range,slotByte,BitVec.add_zero]
    change (m.read (slotAddress initial i)).zeroExtend 64 = BitVec.ofNat 64 (m.read (slotAddress initial i)).toNat
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  · change s.regs.r12 = _
    rw [ready.keySize,fresh]
    simp [input,byteList,keyLoan]

theorem scan_table {g : Grants} {initial : Cpu} {m : Mem} (entry : Entry g initial)
    (data : TableInput initial m) (remaining : Nat) {s : Cpu} {i : Nat}
    (ready : TableCursor data s i) (within : i ≤ count initial) (fuel : remaining = count initial-i) :
    let suffix := data.expected.drop i
    let selected := scan (input initial).key suffix
    ∃ t, Replay initial.rip (continuation initial) s (scanRetirement initial (input initial).key i suffix) t ∧
      t.rip = sitePC initial.rip (tableExit selected.2 (i+selected.1) (count initial)) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs.r15 = BitVec.ofNat 64 (i+selected.1) ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.rsp = s.regs.rsp ∧
      t.flags.df = s.flags.df := by
  have smallCount := entry.countBound
  change count initial ≤ 16 at smallCount
  induction remaining generalizing s i with
  | zero =>
    have indexEnd : i = count initial := by omega
    have empty : data.expected.drop i = [] := List.drop_eq_nil_iff.mpr (by rw [data.length,indexEnd]; exact Nat.le_refl _)
    have gate : s.mem.readSize .q s.regs.rsp ≤ s.regs.r15 := by
      rw [ready.available,ready.index,indexEnd]
      exact Nat.le_refl _
    have native := table_gate entry ready.cursor
    simp only [tableGate,if_pos gate] at native
    rw [ready.frame] at native
    simp only [empty,scan,Nat.add_zero,tableExit,if_pos indexEnd,Bool.false_eq_true,if_false,scanRetirement]
    exact ⟨_, native,rfl,ready.cursor.live,rfl,ready.index,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have hit : i < count initial := by omega
    have hi : i < data.expected.length := data.length.symm ▸ hit
    have limit : i < capacity := Nat.lt_of_lt_of_le hit entry.countBound
    have gate : ¬s.mem.readSize .q s.regs.rsp ≤ s.regs.r15 := by
      rw [ready.available,ready.index]
      change ¬(BitVec.ofNat 64 (count initial)).toNat ≤ (BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : count initial < 2^64),
        Nat.mod_eq_of_lt (by omega : i < 2^64)]
      omega
    let u := tableGate initial.rip s
    have c : Cursor initial.rip 17 u := by
      exact ⟨ready.cursor.loaded,ready.cursor.live,by simp only [u,tableGate,if_neg gate]⟩
    have leading := table_gate entry ready.cursor
    have openKey := open_slot entry c limit ready.index ready.state
    let v := openSlot initial u i
    have vStart : Cursor initial.rip 22 v := ⟨ready.cursor.loaded,ready.cursor.live,rfl⟩
    have current : TableCursor data s i := ready
    obtain ⟨keys,old,fresh,oldBase,newBase⟩ := key_of_slot entry data i hi
    have kStart : KeyCursor keys v 0 := by
      have conversion := address_of_slot ready hi keys old fresh oldBase newBase
      exact conversion
    obtain ⟨w,compared,pc,mem,live,kept⟩ :=
      key_loop (first:={s with mem := m}) entry keys (min keys.old.length keys.new.length)
        vStart kStart (by omega) (by omega) (by omega)
    simp only [List.drop_zero,old,fresh] at pc
    rw [oldBase,newBase,old,fresh] at compared
    have wKeep : preservedKey s w := preserved_trans (s:=s) (u:=v) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ kept
    rw [List.drop_eq_getElem_cons hi]
    cases relation : keyScan data.expected[i].key (input initial).key with
    | eq =>
      rw [relation] at pc
      simp only [scan,relation,Nat.add_zero,tableExit,if_true]
      refine ⟨w, ?_,pc,live,mem,wKeep.2.2.2.2.2.1.trans ready.index,
        wKeep.1,wKeep.2.1,wKeep.2.2.1,wKeep.2.2.2.1,wKeep.2.2.2.2.1,wKeep.2.2.2.2.2.2.1,wKeep.2.2.2.2.2.2.2⟩
      simpa only [scanRetirement,relation,reduceCtorEq,if_false,List.append_nil,List.append_assoc,ready.frame] using
        leading.append (openKey.append compared)
    | gt =>
      rw [relation] at pc
      simp only [scan,relation,Nat.add_zero,tableExit,Bool.false_eq_true,if_false,if_neg (by omega : i ≠ count initial)]
      refine ⟨w, ?_,pc,live,mem,wKeep.2.2.2.2.2.1.trans ready.index,
        wKeep.1,wKeep.2.1,wKeep.2.2.1,wKeep.2.2.2.1,wKeep.2.2.2.2.1,wKeep.2.2.2.2.2.2.1,wKeep.2.2.2.2.2.2.2⟩
      simpa only [scanRetirement,relation,reduceCtorEq,if_false,List.append_nil,List.append_assoc,ready.frame] using
        leading.append (openKey.append compared)
    | lt =>
      rw [relation] at pc
      have atNext : Cursor initial.rip 35 w := ⟨mem.symm ▸ ready.cursor.loaded, live, pc⟩
      let x := (incremented w .r15 (sitePC initial.rip 36)).setRip (sitePC initial.rip 15)
      have next := next_slot entry atNext
      have sp : x.regs.rsp = s.regs.rsp := wKeep.2.2.2.2.2.2.1
      have countReg : x.mem.readSize .q x.regs.rsp = BitVec.ofNat 64 (count initial) := by
        change w.mem.readSize .q x.regs.rsp = _
        rw [mem,sp]
        exact ready.available
      have advance : x.regs.r15 = BitVec.ofNat 64 (i+1) := by
        change w.regs.r15+1#64 = _
        rw [wKeep.2.2.2.2.2.1, ready.index, BitVec.ofNat_add]
      have xReady : TableCursor data x (i+1) :=
        ⟨⟨atNext.loaded,live,rfl⟩,mem.trans ready.memory,wKeep.1.trans ready.state,sp.trans ready.frame,advance,
          countReg,wKeep.2.1.trans ready.key,wKeep.2.2.1.trans ready.keySize⟩
      obtain ⟨t,tail,tPC,tLive,tMem,tIndex,k1,k2,k3,k4,k5,k6,k7⟩ := ih xReady (by omega) (by omega)
      simp only [scan,relation]
      have moved : i + ((scan (input initial).key (data.expected.drop (i+1))).1+1) =
          i+1+(scan (input initial).key (data.expected.drop (i+1))).1 := by omega
      rw [moved]
      refine ⟨t,?_,tPC,tLive,tMem.trans mem,tIndex,k1.trans wKeep.1,k2.trans wKeep.2.1,k3.trans wKeep.2.2.1,
        k4.trans wKeep.2.2.2.1,k5.trans wKeep.2.2.2.2.1,k6.trans sp,k7.trans wKeep.2.2.2.2.2.2.2⟩
      simpa only [scanRetirement,relation,if_true,List.append_assoc,ready.frame] using
        leading.append (openKey.append (compared.append (next.append tail)))

end Discv5.EntrySet.X86_64
