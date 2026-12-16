import Proofs.Discv5PacketEncodeRISCV64Word

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite word_regs)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)

def WordGrant (p : Placement) (s : Machine) (next addr : Address) : Prop :=
  OrdinaryWordWrite (put s .nextPC next) addr (p.physical addr) ∧ addr.toNat % 8 = 0

theorem stored_pc {i j : SiteIndex} (p : Placement) (s : Machine) (addr value : Address)
    (edge : BitVec.ofNat 64 (siteAt linked i).offset + BitVec.ofNat 64 (siteAt linked i).encoding.width =
      BitVec.ofNat 64 (siteAt linked j).offset) :
    (storedWord linked p base i s addr value).regs.get? .PC = some (sitePC linked base j) := by
  unfold storedWord
  rw [read_put,fallPC,sitePC,BitVec.add_assoc,edge,sitePC]

def aadList1 (linked : LinkedImage) (p : Placement) (s : Machine) (base head header : Address) :=
  storedWord linked p base 99 (s) (head + 544#64) (header)
def aadList2 (linked : LinkedImage) (p : Placement) (s : Machine) (base head header : Address) :=
  advanceData (aadList1 linked p s base head header) (sitePC linked base 101) .x5 (536#64)
def aadList3 (linked : LinkedImage) (p : Placement) (s : Machine) (base head header : Address) :=
  storedWord linked p base 101 (aadList2 linked p s base head header) (head + 528#64) (536#64)
def aadList4 (linked : LinkedImage) (p : Placement) (s : Machine) (base head header : Address) :=
  advanceData (aadList3 linked p s base head header) (sitePC linked base 103) .x5 (24#64)
def aadListState (linked : LinkedImage) (p : Placement) (s : Machine) (base head header : Address) :=
  storedWord linked p base 103 (aadList4 linked p s base head header) (head + 536#64) (24#64)

def aadListTrace (linked : LinkedImage) (p : Placement) (s : Machine) (base head header : Address) : List (Machine × Site) :=
  [(s,siteAt linked 99),
   (aadList1 linked p s base head header,siteAt linked 100),
   (aadList2 linked p s base head header,siteAt linked 101),
   (aadList3 linked p s base head header,siteAt linked 102),
   (aadList4 linked p s base head header,siteAt linked 103)]

theorem aadList_path {head header : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 99))
    (get_head : s.regs.get? .x9 = some head)
    (get_header : s.regs.get? .x23 = some header)
    (ready0 : Ready linked p (s) base stop)
    (write0 : WordGrant p (s) (fallPC linked base 99) (head + 544#64))
    (ready1 : Ready linked p (aadList1 linked p s base head header) base stop)
    (ready2 : Ready linked p (aadList2 linked p s base head header) base stop)
    (write2 : WordGrant p (aadList2 linked p s base head header) (fallPC linked base 101) (head + 528#64))
    (ready3 : Ready linked p (aadList3 linked p s base head header) base stop)
    (ready4 : Ready linked p (aadList4 linked p s base head header) base stop)
    (write4 : WordGrant p (aadList4 linked p s base head header) (fallPC linked base 103) (head + 536#64)) :
    let t := aadListState linked p s base head header
    BodyReplay linked base stop s (aadListTrace linked p s base head header) t ∧
    t.regs.get? .PC = some (sitePC linked base 104) := by
  let u1 := aadList1 linked p s base head header
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 99)] u1 := by
    exact store_dword ready0 99 pc
      (.Regidx 23) (.Regidx 9) 544 (head) (header) rfl
      get_head
      get_header write0.1 write0.2
  let u2 := aadList2 linked p s base head header
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 100)] u2 := by
    have run := add_register_immediate ready1 100 (stored_pc (i := 99) (j := 100) _ _ _ _ rfl)
      (.Regidx 0) (.Regidx 5) 536 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := aadList3 linked p s base head header
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 101)] u3 := by
    exact store_dword ready2 101 (read_put _ _ _)
      (.Regidx 5) (.Regidx 9) 528 (head) (536#64) rfl
      (by
        change u2.regs.get? .x9 = some (head)
        simp [u2,aadList1,aadList2,storedWord,word_regs,advanceData,read_put_other,get_head])
      (by
        change u2.regs.get? .x5 = some (536#64)
        simp [u2,aadList1,aadList2,storedWord,advanceData,read_put_other,read_put]) write2.1 write2.2
  let u4 := aadList4 linked p s base head header
  have e3 : BodyReplay linked base stop u3 [(u3,siteAt linked 102)] u4 := by
    have run := add_register_immediate ready3 102 (stored_pc (i := 101) (j := 102) _ _ _ _ rfl)
      (.Regidx 0) (.Regidx 5) 24 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u5 := aadListState linked p s base head header
  have e4 : BodyReplay linked base stop u4 [(u4,siteAt linked 103)] u5 := by
    exact store_dword ready4 103 (read_put _ _ _)
      (.Regidx 5) (.Regidx 9) 536 (head) (24#64) rfl
      (by
        change u4.regs.get? .x9 = some (head)
        simp [u4,aadList1,aadList2,aadList3,aadList4,storedWord,word_regs,advanceData,read_put_other,get_head])
      (by
        change u4.regs.get? .x5 = some (24#64)
        simp [u4,aadList1,aadList2,aadList3,aadList4,storedWord,advanceData,read_put_other,read_put]) write4.1 write4.2
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4)))),stored_pc (i := 103) (j := 104) _ _ _ _ rfl⟩

def plainList1 (linked : LinkedImage) (s : Machine) (base header : Address) :=
  advanceData (s) (sitePC linked base 105) .x5 (header - 16#64)
def plainList2 (linked : LinkedImage) (s : Machine) (base sp header : Address) :=
  advanceData (plainList1 linked s base header) (sitePC linked base 106) .x6 (sp + 112#64)
def plainList3 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp header : Address) :=
  storedWord linked p base 106 (plainList2 linked s base sp header) (sp + 112#64 + 16#64) (header - 16#64)
def plainList4 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp header : Address) :=
  advanceData (plainList3 linked p s base sp header) (sitePC linked base 108) .x17 (520#64)
def plainList5 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp header : Address) :=
  storedWord linked p base 108 (plainList4 linked p s base sp header) (sp + 112#64 + 0#64) (520#64)
def plainList6 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp header : Address) :=
  advanceData (plainList5 linked p s base sp header) (sitePC linked base 110) .x17 (24#64)
def plainListState (linked : LinkedImage) (p : Placement) (s : Machine) (base sp header : Address) :=
  storedWord linked p base 110 (plainList6 linked p s base sp header) (sp + 112#64 + 8#64) (24#64)

def plainListTrace (linked : LinkedImage) (p : Placement) (s : Machine) (base sp header : Address) : List (Machine × Site) :=
  [(s,siteAt linked 104),
   (plainList1 linked s base header,siteAt linked 105),
   (plainList2 linked s base sp header,siteAt linked 106),
   (plainList3 linked p s base sp header,siteAt linked 107),
   (plainList4 linked p s base sp header,siteAt linked 108),
   (plainList5 linked p s base sp header,siteAt linked 109),
   (plainList6 linked p s base sp header,siteAt linked 110)]

theorem plainList_path {sp header : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 104))
    (get_sp : s.regs.get? .x2 = some sp)
    (get_header : s.regs.get? .x23 = some header)
    (ready0 : Ready linked p (s) base stop)
    (ready1 : Ready linked p (plainList1 linked s base header) base stop)
    (ready2 : Ready linked p (plainList2 linked s base sp header) base stop)
    (write2 : WordGrant p (plainList2 linked s base sp header) (fallPC linked base 106) (sp + 112#64 + 16#64))
    (ready3 : Ready linked p (plainList3 linked p s base sp header) base stop)
    (ready4 : Ready linked p (plainList4 linked p s base sp header) base stop)
    (write4 : WordGrant p (plainList4 linked p s base sp header) (fallPC linked base 108) (sp + 112#64 + 0#64))
    (ready5 : Ready linked p (plainList5 linked p s base sp header) base stop)
    (ready6 : Ready linked p (plainList6 linked p s base sp header) base stop)
    (write6 : WordGrant p (plainList6 linked p s base sp header) (fallPC linked base 110) (sp + 112#64 + 8#64)) :
    let t := plainListState linked p s base sp header
    BodyReplay linked base stop s (plainListTrace linked p s base sp header) t ∧
    t.regs.get? .PC = some (sitePC linked base 111) := by
  let u1 := plainList1 linked s base header
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 104)] u1 := by
    have run := add_register_immediate ready0 104 pc
      (.Regidx 23) (.Regidx 5) (-16) (header) rfl get_header
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc,
      show header + (-16 : BitVec 12).signExtend 64 = header - 16#64 by rw [BitVec.sub_eq_add_neg]; rfl] at run
    exact run
  let u2 := plainList2 linked s base sp header
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 105)] u2 := by
    have run := add_register_immediate ready1 105 (read_put _ _ _)
      (.Regidx 2) (.Regidx 6) 112 (sp) rfl (by
        change u1.regs.get? .x2 = some (sp)
        simp [u1,plainList1,advanceData,read_put_other,get_sp])
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := plainList3 linked p s base sp header
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 106)] u3 := by
    exact store_dword ready2 106 (read_put _ _ _)
      (.Regidx 5) (.Regidx 6) 16 (sp + 112#64) (header - 16#64) rfl
      (by
        change u2.regs.get? .x6 = some (sp + 112#64)
        simp [u2,plainList1,plainList2,advanceData,read_put_other,read_put])
      (by
        change u2.regs.get? .x5 = some (header - 16#64)
        simp [u2,plainList1,plainList2,advanceData,read_put_other,read_put]) write2.1 write2.2
  let u4 := plainList4 linked p s base sp header
  have e3 : BodyReplay linked base stop u3 [(u3,siteAt linked 107)] u4 := by
    have run := add_register_immediate ready3 107 (stored_pc (i := 106) (j := 107) _ _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 520 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u5 := plainList5 linked p s base sp header
  have e4 : BodyReplay linked base stop u4 [(u4,siteAt linked 108)] u5 := by
    exact store_dword ready4 108 (read_put _ _ _)
      (.Regidx 17) (.Regidx 6) 0 (sp + 112#64) (520#64) rfl
      (by
        change u4.regs.get? .x6 = some (sp + 112#64)
        simp [u4,plainList1,plainList2,plainList3,plainList4,storedWord,word_regs,advanceData,read_put_other,read_put])
      (by
        change u4.regs.get? .x17 = some (520#64)
        simp [u4,plainList1,plainList2,plainList3,plainList4,storedWord,advanceData,read_put_other,read_put]) write4.1 write4.2
  let u6 := plainList6 linked p s base sp header
  have e5 : BodyReplay linked base stop u5 [(u5,siteAt linked 109)] u6 := by
    have run := add_register_immediate ready5 109 (stored_pc (i := 108) (j := 109) _ _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 24 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u7 := plainListState linked p s base sp header
  have e6 : BodyReplay linked base stop u6 [(u6,siteAt linked 110)] u7 := by
    exact store_dword ready6 110 (read_put _ _ _)
      (.Regidx 17) (.Regidx 6) 8 (sp + 112#64) (24#64) rfl
      (by
        change u6.regs.get? .x6 = some (sp + 112#64)
        simp [u6,plainList1,plainList2,plainList3,plainList4,plainList5,plainList6,storedWord,word_regs,advanceData,read_put_other,read_put])
      (by
        change u6.regs.get? .x17 = some (24#64)
        simp [u6,plainList1,plainList2,plainList3,plainList4,plainList5,plainList6,storedWord,advanceData,read_put_other,read_put]) write6.1 write6.2
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4.append (e5.append (e6)))))),stored_pc (i := 110) (j := 111) _ _ _ _ rfl⟩

def maskList1 (linked : LinkedImage) (s : Machine) (base sp : Address) :=
  advanceData (s) (sitePC linked base 112) .x6 (sp + 632#64)
def maskList2 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  storedWord linked p base 112 (maskList1 linked s base sp) (sp + 632#64 + 16#64) (0#64)
def maskList3 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  advanceData (maskList2 linked p s base sp) (sitePC linked base 114) .x17 (520#64)
def maskList4 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  storedWord linked p base 114 (maskList3 linked p s base sp) (sp + 632#64 + 0#64) (520#64)
def maskList5 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  advanceData (maskList4 linked p s base sp) (sitePC linked base 116) .x17 (24#64)
def maskListState (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  storedWord linked p base 116 (maskList5 linked p s base sp) (sp + 632#64 + 8#64) (24#64)

def maskListTrace (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) : List (Machine × Site) :=
  [(s,siteAt linked 111),
   (maskList1 linked s base sp,siteAt linked 112),
   (maskList2 linked p s base sp,siteAt linked 113),
   (maskList3 linked p s base sp,siteAt linked 114),
   (maskList4 linked p s base sp,siteAt linked 115),
   (maskList5 linked p s base sp,siteAt linked 116)]

theorem maskList_path {sp : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 111))
    (get_sp : s.regs.get? .x2 = some sp)
    (ready0 : Ready linked p (s) base stop)
    (ready1 : Ready linked p (maskList1 linked s base sp) base stop)
    (write1 : WordGrant p (maskList1 linked s base sp) (fallPC linked base 112) (sp + 632#64 + 16#64))
    (ready2 : Ready linked p (maskList2 linked p s base sp) base stop)
    (ready3 : Ready linked p (maskList3 linked p s base sp) base stop)
    (write3 : WordGrant p (maskList3 linked p s base sp) (fallPC linked base 114) (sp + 632#64 + 0#64))
    (ready4 : Ready linked p (maskList4 linked p s base sp) base stop)
    (ready5 : Ready linked p (maskList5 linked p s base sp) base stop)
    (write5 : WordGrant p (maskList5 linked p s base sp) (fallPC linked base 116) (sp + 632#64 + 8#64)) :
    let t := maskListState linked p s base sp
    BodyReplay linked base stop s (maskListTrace linked p s base sp) t ∧
    t.regs.get? .PC = some (sitePC linked base 117) := by
  let u1 := maskList1 linked s base sp
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 111)] u1 := by
    have run := add_register_immediate ready0 111 pc
      (.Regidx 2) (.Regidx 6) 632 (sp) rfl get_sp
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := maskList2 linked p s base sp
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 112)] u2 := by
    exact store_dword ready1 112 (read_put _ _ _)
      (.Regidx 0) (.Regidx 6) 16 (sp + 632#64) (0#64) rfl
      (by
        change u1.regs.get? .x6 = some (sp + 632#64)
        simp [u1,maskList1,advanceData,read_put_other,read_put])
      rfl write1.1 write1.2
  let u3 := maskList3 linked p s base sp
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 113)] u3 := by
    have run := add_register_immediate ready2 113 (stored_pc (i := 112) (j := 113) _ _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 520 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u4 := maskList4 linked p s base sp
  have e3 : BodyReplay linked base stop u3 [(u3,siteAt linked 114)] u4 := by
    exact store_dword ready3 114 (read_put _ _ _)
      (.Regidx 17) (.Regidx 6) 0 (sp + 632#64) (520#64) rfl
      (by
        change u3.regs.get? .x6 = some (sp + 632#64)
        simp [u3,maskList1,maskList2,maskList3,storedWord,word_regs,advanceData,read_put_other,read_put])
      (by
        change u3.regs.get? .x17 = some (520#64)
        simp [u3,maskList1,maskList2,maskList3,storedWord,advanceData,read_put_other,read_put]) write3.1 write3.2
  let u5 := maskList5 linked p s base sp
  have e4 : BodyReplay linked base stop u4 [(u4,siteAt linked 115)] u5 := by
    have run := add_register_immediate ready4 115 (stored_pc (i := 114) (j := 115) _ _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 24 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u6 := maskListState linked p s base sp
  have e5 : BodyReplay linked base stop u5 [(u5,siteAt linked 116)] u6 := by
    exact store_dword ready5 116 (read_put _ _ _)
      (.Regidx 17) (.Regidx 6) 8 (sp + 632#64) (24#64) rfl
      (by
        change u5.regs.get? .x6 = some (sp + 632#64)
        simp [u5,maskList1,maskList2,maskList3,maskList4,maskList5,storedWord,word_regs,advanceData,read_put_other,read_put])
      (by
        change u5.regs.get? .x17 = some (24#64)
        simp [u5,maskList1,maskList2,maskList3,maskList4,maskList5,storedWord,advanceData,read_put_other,read_put]) write5.1 write5.2
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4.append (e5))))),stored_pc (i := 116) (j := 117) _ _ _ _ rfl⟩

def wireList1 (linked : LinkedImage) (s : Machine) (base : Address) :=
  advanceData (s) (sitePC linked base 127) .x5 (24#64)
def wireList2 (linked : LinkedImage) (p : Placement) (s : Machine) (base out : Address) :=
  storedWord linked p base 127 (wireList1 linked s base) (out + 8#64) (24#64)
def wireListState (linked : LinkedImage) (p : Placement) (s : Machine) (base out total : Address) :=
  storedWord linked p base 128 (wireList2 linked p s base out) (out + 16#64) (total)

def wireListTrace (linked : LinkedImage) (p : Placement) (s : Machine) (base out : Address) : List (Machine × Site) :=
  [(s,siteAt linked 126),
   (wireList1 linked s base,siteAt linked 127),
   (wireList2 linked p s base out,siteAt linked 128)]

theorem wireList_path {out total : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 126))
    (get_out : s.regs.get? .x21 = some out)
    (get_total : s.regs.get? .x24 = some total)
    (ready0 : Ready linked p (s) base stop)
    (ready1 : Ready linked p (wireList1 linked s base) base stop)
    (write1 : WordGrant p (wireList1 linked s base) (fallPC linked base 127) (out + 8#64))
    (ready2 : Ready linked p (wireList2 linked p s base out) base stop)
    (write2 : WordGrant p (wireList2 linked p s base out) (fallPC linked base 128) (out + 16#64)) :
    let t := wireListState linked p s base out total
    BodyReplay linked base stop s (wireListTrace linked p s base out) t ∧
    t.regs.get? .PC = some (sitePC linked base 129) := by
  let u1 := wireList1 linked s base
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 126)] u1 := by
    have run := add_register_immediate ready0 126 pc
      (.Regidx 0) (.Regidx 5) 24 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := wireList2 linked p s base out
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 127)] u2 := by
    exact store_dword ready1 127 (read_put _ _ _)
      (.Regidx 5) (.Regidx 21) 8 (out) (24#64) rfl
      (by
        change u1.regs.get? .x21 = some (out)
        simp [u1,wireList1,advanceData,read_put_other,get_out])
      (by
        change u1.regs.get? .x5 = some (24#64)
        simp [u1,wireList1,advanceData,read_put_other,read_put]) write1.1 write1.2
  let u3 := wireListState linked p s base out total
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 128)] u3 := by
    exact store_dword ready2 128 (stored_pc (i := 127) (j := 128) _ _ _ _ rfl)
      (.Regidx 24) (.Regidx 21) 16 (out) (total) rfl
      (by
        change u2.regs.get? .x21 = some (out)
        simp [u2,wireList1,wireList2,storedWord,word_regs,advanceData,read_put_other,get_out])
      (by
        change u2.regs.get? .x24 = some (total)
        simp [u2,wireList1,wireList2,storedWord,word_regs,advanceData,read_put_other,get_total]) write2.1 write2.2
  exact ⟨e0.append (e1.append (e2)),stored_pc (i := 128) (j := 129) _ _ _ _ rfl⟩

def tailSlotState (linked : LinkedImage) (s : Machine) (base dest : Address) :=
  advanceData (s) (sitePC linked base 137) .x25 (dest)

def tailSlotTrace (linked : LinkedImage) (s : Machine) : List (Machine × Site) :=
  [(s,siteAt linked 136)]

theorem tailSlot_path {dest : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 136))
    (get_dest : s.regs.get? .x10 = some dest)
    (ready0 : Ready linked p (s) base stop) :
    let t := tailSlotState linked s base dest
    BodyReplay linked base stop s (tailSlotTrace linked s) t ∧
    t.regs.get? .PC = some (sitePC linked base 137) := by
  let u1 := tailSlotState linked s base dest
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 136)] u1 := by
    have run := move_register ready0 136 pc
      (.Regidx 10) (.Regidx 25) (dest) rfl get_dest
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  exact ⟨e0,read_put _ _ _⟩

def cipherList1 (linked : LinkedImage) (s : Machine) (base sp : Address) :=
  advanceData (s) (sitePC linked base 140) .x6 (sp + 1152#64)
def cipherList2 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  storedWord linked p base 140 (cipherList1 linked s base sp) (sp + 1152#64 + 16#64) (0#64)
def cipherList3 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  advanceData (cipherList2 linked p s base sp) (sitePC linked base 142) .x17 (1304#64)
def cipherList4 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  storedWord linked p base 142 (cipherList3 linked p s base sp) (sp + 1152#64 + 0#64) (1304#64)
def cipherList5 (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  advanceData (cipherList4 linked p s base sp) (sitePC linked base 144) .x17 (24#64)
def cipherListState (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) :=
  storedWord linked p base 144 (cipherList5 linked p s base sp) (sp + 1152#64 + 8#64) (24#64)

def cipherListTrace (linked : LinkedImage) (p : Placement) (s : Machine) (base sp : Address) : List (Machine × Site) :=
  [(s,siteAt linked 139),
   (cipherList1 linked s base sp,siteAt linked 140),
   (cipherList2 linked p s base sp,siteAt linked 141),
   (cipherList3 linked p s base sp,siteAt linked 142),
   (cipherList4 linked p s base sp,siteAt linked 143),
   (cipherList5 linked p s base sp,siteAt linked 144)]

theorem cipherList_path {sp : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 139))
    (get_sp : s.regs.get? .x2 = some sp)
    (ready0 : Ready linked p (s) base stop)
    (ready1 : Ready linked p (cipherList1 linked s base sp) base stop)
    (write1 : WordGrant p (cipherList1 linked s base sp) (fallPC linked base 140) (sp + 1152#64 + 16#64))
    (ready2 : Ready linked p (cipherList2 linked p s base sp) base stop)
    (ready3 : Ready linked p (cipherList3 linked p s base sp) base stop)
    (write3 : WordGrant p (cipherList3 linked p s base sp) (fallPC linked base 142) (sp + 1152#64 + 0#64))
    (ready4 : Ready linked p (cipherList4 linked p s base sp) base stop)
    (ready5 : Ready linked p (cipherList5 linked p s base sp) base stop)
    (write5 : WordGrant p (cipherList5 linked p s base sp) (fallPC linked base 144) (sp + 1152#64 + 8#64)) :
    let t := cipherListState linked p s base sp
    BodyReplay linked base stop s (cipherListTrace linked p s base sp) t ∧
    t.regs.get? .PC = some (sitePC linked base 145) := by
  let u1 := cipherList1 linked s base sp
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 139)] u1 := by
    have run := add_register_immediate ready0 139 pc
      (.Regidx 2) (.Regidx 6) 1152 (sp) rfl get_sp
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := cipherList2 linked p s base sp
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 140)] u2 := by
    exact store_dword ready1 140 (read_put _ _ _)
      (.Regidx 0) (.Regidx 6) 16 (sp + 1152#64) (0#64) rfl
      (by
        change u1.regs.get? .x6 = some (sp + 1152#64)
        simp [u1,cipherList1,advanceData,read_put_other,read_put])
      rfl write1.1 write1.2
  let u3 := cipherList3 linked p s base sp
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 141)] u3 := by
    have run := add_register_immediate ready2 141 (stored_pc (i := 140) (j := 141) _ _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 1304 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u4 := cipherList4 linked p s base sp
  have e3 : BodyReplay linked base stop u3 [(u3,siteAt linked 142)] u4 := by
    exact store_dword ready3 142 (read_put _ _ _)
      (.Regidx 17) (.Regidx 6) 0 (sp + 1152#64) (1304#64) rfl
      (by
        change u3.regs.get? .x6 = some (sp + 1152#64)
        simp [u3,cipherList1,cipherList2,cipherList3,storedWord,word_regs,advanceData,read_put_other,read_put])
      (by
        change u3.regs.get? .x17 = some (1304#64)
        simp [u3,cipherList1,cipherList2,cipherList3,storedWord,advanceData,read_put_other,read_put]) write3.1 write3.2
  let u5 := cipherList5 linked p s base sp
  have e4 : BodyReplay linked base stop u4 [(u4,siteAt linked 143)] u5 := by
    have run := add_register_immediate ready4 143 (stored_pc (i := 142) (j := 143) _ _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 24 (0#64) rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u6 := cipherListState linked p s base sp
  have e5 : BodyReplay linked base stop u5 [(u5,siteAt linked 144)] u6 := by
    exact store_dword ready5 144 (read_put _ _ _)
      (.Regidx 17) (.Regidx 6) 8 (sp + 1152#64) (24#64) rfl
      (by
        change u5.regs.get? .x6 = some (sp + 1152#64)
        simp [u5,cipherList1,cipherList2,cipherList3,cipherList4,cipherList5,storedWord,word_regs,advanceData,read_put_other,read_put])
      (by
        change u5.regs.get? .x17 = some (24#64)
        simp [u5,cipherList1,cipherList2,cipherList3,cipherList4,cipherList5,storedWord,advanceData,read_put_other,read_put]) write5.1 write5.2
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4.append (e5))))),stored_pc (i := 144) (j := 145) _ _ _ _ rfl⟩

end Discv5.PacketEncode.RISCV64
