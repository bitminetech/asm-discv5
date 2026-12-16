import Proofs.Discv5PacketEncodeARM64Limit

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem low_step {i : Site} (rel : Relocations base p calls) (start : Cursor base calls i s)
    (no : Site) (delta a b : Addr)
    (op : (instructions base p)[i.val]! = .bCond .CC delta)
    (flags : s.pstate = compareFlags a b)
    (jump : BitVec.ofNat 64 (4*i.val) + delta = BitVec.ofNat 64 (4*148))
    (fall : BitVec.ofNat 64 (4*i.val) + 4#64 = BitVec.ofNat 64 (4*no.val)) :
    let dst : Site := if a < b then 148 else no
    Path base calls s [(s,.bCond .CC delta)] (s.setPC (sitePC base dst)) ∧
    Cursor base calls dst (s.setPC (sitePC base dst)) := by
  have run : (program base calls).evalInst (.bCond .CC delta) s =
      s.setPC (sitePC base (if a < b then 148 else no)) := by
    have h := Discv5.Action.ARM64.branch_low base s delta a b flags
    change (Discv5.Action.ARM64.program base).evalInst (.bCond .CC delta) s = _
    rw [h]
    by_cases hlt : a < b
    · rw [if_pos (BitVec.lt_def.mp hlt),if_pos hlt,start.pc,sitePC,BitVec.add_assoc,jump]; rfl
    · rw [if_neg (mt BitVec.lt_def.mpr hlt),if_neg hlt]
      change s.setPC (s.pc + 4#64) = _
      rw [start.pc,sitePC,BitVec.add_assoc,fall]; rfl
  exact ⟨start.more rel op run (.done _),start.live,rfl,start.image⟩

def smallStatus (s : State) := (s.writeReg64 .x0 1#64).advancePC
def capacityRead (s : State) (cap : Addr) := ((smallStatus s).writeReg64 (.gpr 9) cap).advancePC
def capacitySub (s : State) (cap : Addr) :=
  (((capacityRead s cap).writeReg64 (.gpr 9) (cap-24#64)).setPState (compareFlags cap 24#64)).advancePC

def capacitySite (cap total : Addr) : Site :=
  if cap < 24#64 then 148 else if cap - 24#64 < total then 148 else 43

def capacityMid (base : Addr) (s : State) (cap : Addr) :=
  (capacitySub s cap).setPC (sitePC base 41)
def capacityCmp (base : Addr) (s : State) (cap : Addr) :=
  compared (capacityMid base s cap) (cap-24#64) (s.readReg64 (.gpr 26))

def capacityState (base : Addr) (s : State) (cap : Addr) :=
  if cap < 24#64 then (capacitySub s cap).setPC (sitePC base 148)
  else (capacityCmp base s cap).setPC (sitePC base (if cap-24#64 < s.readReg64 (.gpr 26) then 148 else 43))

def capacityTrace (base : Addr) (s : State) (cap : Addr) : List (State × Instr) :=
  let first : List (State × Instr) :=
    [(s,.moveWide .W64 .MOVZ .x0 1 0),
     (smallStatus s,.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 0)),
     (capacityRead s cap,.addSubImm .W64 .SUBS (.gpr 9) (.gpr 9) 24 false),
     (capacitySub s cap,.bCond .CC 432)]
  if cap < 24#64 then first else first ++
    [(capacityMid base s cap,.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 26) .LSL 0),
     (capacityCmp base s cap,.bCond .CC 424)]

theorem capacity_path (rel : Relocations base p calls) (start : Cursor base calls 37 s)
    {cap : Addr} (readable : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true)
    (loaded : s.mem.read64 (s.readReg64 (.gpr 23)) = cap) :
    Path base calls s (capacityTrace base s cap) (capacityState base s cap) ∧
    Cursor base calls (capacitySite cap (s.readReg64 (.gpr 26))) (capacityState base s cap) := by
  let a := smallStatus s
  let b := capacityRead s cap
  let c := capacitySub s cap
  let d := capacityMid base s cap
  let e := capacityCmp base s cap
  have ca : Cursor base calls 38 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have cb : Cursor base calls 39 b := by
    refine ⟨start.live,?_,start.image⟩
    change a.pc + 4#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]; rfl
  have cc : Cursor base calls 40 c := by
    refine ⟨start.live,?_,start.image⟩
    change b.pc + 4#64 = _
    rw [cb.pc,sitePC,BitVec.add_assoc]; rfl
  have grant : a.mem.canRead (a.readReg64 (.gpr 23) + 0#64) 8 = true := by
    rw [BitVec.add_zero]; exact readable
  have load := Discv5.Action.ARM64.load_gpr base a 9 23 0#64 grant
  have val : a.mem.read64 (a.readReg64 (.gpr 23)) = cap := loaded
  rw [BitVec.add_zero,val] at load
  have sub : (program base calls).evalInst (.addSubImm .W64 .SUBS (.gpr 9) (.gpr 9) 24 false) b = c := by
    change ((b.writeReg64 (.gpr 9) (AddWithCarry64 cap (~~~24#64) true).1).setPState
      (compareFlags cap 24#64)).advancePC = _
    rw [subtract]; rfl
  have first : Path base calls s
      [(s,.moveWide .W64 .MOVZ .x0 1 0),(a,.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 0)),
       (b,.addSubImm .W64 .SUBS (.gpr 9) (.gpr 9) 24 false)] c :=
    start.more rel rfl rfl (ca.more rel rfl load (cb.more rel rfl sub (.done _)))
  have guard := low_step rel cc 41 432 cap 24#64 rfl rfl rfl rfl
  by_cases short : cap < 24#64
  · simp only [capacityTrace,capacityState,capacitySite,if_pos short] at guard ⊢
    exact ⟨first.append guard.1,guard.2⟩
  simp only [capacityTrace,capacityState,capacitySite,if_neg short] at guard ⊢
  have cd : Cursor base calls 41 d := guard.2
  have ce : Cursor base calls 42 e := by
    refine ⟨start.live,?_,start.image⟩
    change d.pc + 4#64 = _
    rw [cd.pc,sitePC,BitVec.add_assoc]; rfl
  have cmp := Discv5.Action.ARM64.compare_gpr base d (.gpr 9) (.gpr 26)
  have last := low_step rel ce 43 424 (cap-24#64) (s.readReg64 (.gpr 26)) rfl rfl rfl rfl
  exact ⟨(first.append guard.1).append (cd.more rel rfl cmp last.1),last.2⟩

theorem capacity_result (base : Addr) (s : State) (cap : Addr) :
    let t := capacityState base s cap
    t.readReg64 .x0 = 1#64 ∧ t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26) ∧
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.sp = s.sp ∧ t.mem = s.mem := by
  dsimp only [capacityState]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
