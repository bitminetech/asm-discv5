import ImportedProofs.Discv5RequestEnd.RISCV64Respond
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {v : Address}

theorem Start.node_cell (o : Start p base l i book d code initial) {off size : Nat}
    (base : i.nodes = l.state+2096) (small : n < NodeFind.slotCount)
    (limit : off+size ≤ 448) (positive : 0 < size) :
    SendMessage.Within (⟨peerBase i n+BitVec.ofNat 64 off,size⟩ : Crypto.Baseline.Region) l.stateArea := by
  rw [← field_base base n off size]
  exact field_inside o.space.valid small limit positive

theorem Start.aligned_stamp (o : Start p base l i book d code initial) (baseAddr : i.nodes = l.state+2096)
    (small : n < NodeFind.slotCount) : (peerBase i n+128).toNat % 8 = 0 := by
  have num : n < 442 := small
  have len : l.stateArea.bytes = 245392 := rfl
  have eq : (peerBase i n+128).toNat = l.state.toNat+(2096+448*n+128) := by
    rw [← node_address baseAddr]
    change (l.state + BitVec.ofNat 64 (2096+448*n) + 128#64).toNat = _
    rw [BitVec.add_assoc,show 128#64 = BitVec.ofNat 64 128 from rfl,← BitVec.ofNat_add]
    exact SendMessage.offset_nat (n := 8) o.space.valid.state.1 (by omega) (by decide)
  rw [eq]
  have := o.linear.aligned
  omega

theorem write_finishCheck (o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 26) s)
    (cell : SendMessage.Within (⟨(q+108),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard p base initial s)
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put s .nextPC (fallPC base 26)) (q+108) (p.physical (q+108)) 1) :
    let t := (finishCheckState p base q s)
    BodyReplay base (link initial) s (finishCheckTrace base q) t ∧
      Located p base l code initial q (sitePC base 27) t ∧
      RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+108) 1 0 := by
  let t := (finishCheckState p base q s)
  have path := finishCheck_run (guard _ (.refl s) rfl) h.pc h.loc grant
  have map := o.linear.mapped o.space cell (by decide) (Nat.mod_one _)
  have pc : t.regs.get? .PC = some (sitePC base 27) := by
    unfold t finishCheckState stored8
    rw [read_put,fallPC,pc_add base 26 27 _ rfl]
  have carry : Carry s t := (Carry.refl _).store (fallPC base 26) rfl
  have write : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+108) 1 0 :=
    RequestDispatch.RISCV64.store1 s (q+108) 0 map
  have pins := h.toPinned.edit o cell write pc carry
  exact ⟨path,⟨pins,(carry.reg .x20 (by decide) (by decide) (by decide) (by decide)).trans h.loc⟩,write⟩

theorem write_setLive (o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 29) s)
    (cell : SendMessage.Within (⟨(q+106),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard p base initial s)
    (input : s.regs.get? .x5 = some 1)
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put s .nextPC (fallPC base 29)) (q+106) (p.physical (q+106)) 1) :
    let t := (setLiveState p base q s)
    BodyReplay base (link initial) s (setLiveTrace base q) t ∧
      Located p base l code initial q (sitePC base 30) t ∧
      RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+106) 1 1 := by
  let t := (setLiveState p base q s)
  have path := setLive_run (guard _ (.refl s) rfl) h.pc h.loc input grant
  have map := o.linear.mapped o.space cell (by decide) (Nat.mod_one _)
  have pc : t.regs.get? .PC = some (sitePC base 30) := by
    unfold t setLiveState stored8
    rw [read_put,fallPC,pc_add base 29 30 _ rfl]
  have carry : Carry s t := (Carry.refl _).store (fallPC base 29) rfl
  have write : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+106) 1 1 :=
    RequestDispatch.RISCV64.store1 s (q+106) 1 map
  have pins := h.toPinned.edit o cell write pc carry
  exact ⟨path,⟨pins,(carry.reg .x20 (by decide) (by decide) (by decide) (by decide)).trans h.loc⟩,write⟩

theorem write_resetCount (o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 30) s)
    (cell : SendMessage.Within (⟨(q+107),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard p base initial s)
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put s .nextPC (fallPC base 30)) (q+107) (p.physical (q+107)) 1) :
    let t := (resetCountState p base q s)
    BodyReplay base (link initial) s (resetCountTrace base q) t ∧
      Located p base l code initial q (sitePC base 31) t ∧
      RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+107) 1 0 := by
  let t := (resetCountState p base q s)
  have path := resetCount_run (guard _ (.refl s) rfl) h.pc h.loc grant
  have map := o.linear.mapped o.space cell (by decide) (Nat.mod_one _)
  have pc : t.regs.get? .PC = some (sitePC base 31) := by
    unfold t resetCountState stored8
    rw [read_put,fallPC,pc_add base 30 31 _ rfl]
  have carry : Carry s t := (Carry.refl _).store (fallPC base 30) rfl
  have write : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+107) 1 0 :=
    RequestDispatch.RISCV64.store1 s (q+107) 0 map
  have pins := h.toPinned.edit o cell write pc carry
  exact ⟨path,⟨pins,(carry.reg .x20 (by decide) (by decide) (by decide) (by decide)).trans h.loc⟩,write⟩

theorem write_setCount (o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 34) s)
    (cell : SendMessage.Within (⟨(q+107),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard p base initial s)
    (input : s.regs.get? .x5 = some v)
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put s .nextPC (fallPC base 34)) (q+107) (p.physical (q+107)) 1) :
    let t := (setCountState p base q v s)
    BodyReplay base (link initial) s (setCountTrace base q) t ∧
      Located p base l code initial q (sitePC base 35) t ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+107) 1 v := by
  let t := (setCountState p base q v s)
  have path := setCount_run (guard _ (.refl s) rfl) h.pc h.loc input grant
  have map := o.linear.mapped o.space cell (by decide) (Nat.mod_one _)
  have pc : t.regs.get? .PC = some (sitePC base 35) := by
    unfold t setCountState stored8
    rw [read_put,fallPC,pc_add base 34 35 _ rfl]
  have carry : Carry s t := (Carry.refl _).store (fallPC base 34) rfl
  have write : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+107) 1 v :=
    RequestDispatch.RISCV64.store1 s (q+107) v map
  have pins := h.toPinned.edit o cell write pc carry
  have reg : t.regs.get? .x5 = s.regs.get? .x5 := by
    unfold t setCountState stored8
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put_other _ _ _ _ (by decide)
  exact ⟨path,⟨pins,(carry.reg .x20 (by decide) (by decide) (by decide) (by decide)).trans h.loc⟩,reg,write⟩

theorem write_timestamp (o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 36) s)
    (cell : SendMessage.Within (⟨(q+128),8⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard p base initial s)
    (input : s.regs.get? .x6 = some v)
    (grant : Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 36)) (q+128) (p.physical (q+128)))
    (align : (q+128).toNat % 8 = 0) :
    let t := (timestampState p base q v s)
    BodyReplay base (link initial) s (timestampTrace base q) t ∧
      Located p base l code initial q (sitePC base 37) t ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+128) 8 v := by
  let t := (timestampState p base q v s)
  have path := timestamp_run (guard _ (.refl s) rfl) h.pc h.loc input grant align
  have map := o.linear.mapped o.space cell (by decide) align
  have pc : t.regs.get? .PC = some (sitePC base 37) := by
    unfold t timestampState storedWord
    rw [read_put,fallPC,pc_add base 36 37 _ rfl]
  have carry : Carry s t := (Carry.refl _).store (fallPC base 36) rfl
  have write : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) (q+128) 8 v :=
    RequestDispatch.RISCV64.store8 s (q+128) v map
  have pins := h.toPinned.edit o cell write pc carry
  have reg : t.regs.get? .x5 = s.regs.get? .x5 := by
    unfold t timestampState storedWord
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put_other _ _ _ _ (by decide)
  exact ⟨path,⟨pins,(carry.reg .x20 (by decide) (by decide) (by decide) (by decide)).trans h.loc⟩,reg,write⟩

end Discv5.RequestEnd.RISCV64
