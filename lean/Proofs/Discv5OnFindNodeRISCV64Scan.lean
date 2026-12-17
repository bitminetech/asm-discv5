import Proofs.Discv5OnFindNodeRISCV64Arithmetic
namespace Discv5.OnFindNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def beginMembersTrace (base v26 : Address) := [observe (sitePC base 83) (siteAt 83) (v26 + 8#64),
  mark base 84,
  mark base 85,
  mark base 86,
  mark base 87]

def beginMembersState (base word : Address) (s : Machine) :=
  let t84 := advanceData s (sitePC base 84) .x5 word
  let t85 := advanceData t84 (sitePC base 85) .x17 4096
  let t86 := advanceData t85 (sitePC base 86) .x17 2096
  let t87 := advanceData t86 (sitePC base 87) .x23 (word + 2096)
  let t88 := advanceData t87 (sitePC base 88) .x24 442
  t88

theorem beginMembers_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 83))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 8#64))
    (data : mappedBytes (view p s) (v26 + 8#64) 8 = word) :
    BodyReplay base stop s (beginMembersTrace base v26) (beginMembersState base word s) ∧
      Kept s (beginMembersState base word s) := by
  let t84 := advanceData s (sitePC base 84) .x5 word
  let t85 := advanceData t84 (sitePC base 85) .x17 4096
  let t86 := advanceData t85 (sitePC base 86) .x17 2096
  let t87 := advanceData t86 (sitePC base 87) .x23 (word + 2096)
  let t88 := advanceData t87 (sitePC base 88) .x24 442
  have k84 : Kept s t84 := advance_kept (.refl s) _ _ _ rfl
  have k85 : Kept s t85 := advance_kept k84 _ _ _ rfl
  have k86 : Kept s t86 := advance_kept k85 _ _ _ rfl
  have k87 : Kept s t87 := advance_kept k86 _ _ _ rfl
  have k88 : Kept s t88 := advance_kept k87 _ _ _ rfl
  have r83 : BodyReplay base stop s [observe (sitePC base 83) (siteAt 83) (v26 + 8#64)] t84 := by
    have addr : effectiveAddress s (siteAt 83) = (v26 + 8#64) := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 83) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 83 pc (.Regidx 26) (.Regidx 5) 8 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 83 84 _ rfl] at path
    exact path
  have r84 : BodyReplay base stop t84 [mark base 84] t85 := by
    have run := upper_register (region _ k84 rfl) 84 (read_put _ _ _)
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 84 85 _ rfl] at run
    exact run
  have r85 : BodyReplay base stop t85 [mark base 85] t86 := by
    have h17 : t85.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k85 rfl) 85 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-2000) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 85 86 _ rfl] at run
    exact run
  have r86 : BodyReplay base stop t86 [mark base 86] t87 := by
    have h5 : t86.regs.get? .x5 = some word :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide))))
    have h17 : t86.regs.get? .x17 = some 2096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k86 rfl) 86 (read_put _ _ _)
      (.Regidx 17) (.Regidx 5) (.Regidx 23) word 2096 rfl h5 h17
    rw [registerStep,fallPC,pc_add _ 86 87 _ rfl] at run
    exact run
  have r87 : BodyReplay base stop t87 [mark base 87] t88 := by
    have run := add_register_immediate (region _ k87 rfl) 87 (read_put _ _ _)
      (.Regidx 0) (.Regidx 24) (442) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 87 88 _ rfl] at run
    exact run
  exact ⟨r83.append (r84.append (r85.append (r86.append (r87)))),k88⟩

def localIdentityTrace (base v26 : Address) := [observe (sitePC base 95) (siteAt 95) (v26 + 8#64),
  mark base 96]

def localIdentityState (base word : Address) (s : Machine) :=
  let t96 := advanceData s (sitePC base 96) .x5 word
  let t97 := advanceData t96 (sitePC base 97) .x10 (word + 72)
  t97

theorem localIdentity_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 95))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 8#64))
    (data : mappedBytes (view p s) (v26 + 8#64) 8 = word) :
    BodyReplay base stop s (localIdentityTrace base v26) (localIdentityState base word s) ∧
      Kept s (localIdentityState base word s) := by
  let t96 := advanceData s (sitePC base 96) .x5 word
  let t97 := advanceData t96 (sitePC base 97) .x10 (word + 72)
  have k96 : Kept s t96 := advance_kept (.refl s) _ _ _ rfl
  have k97 : Kept s t97 := advance_kept k96 _ _ _ rfl
  have r95 : BodyReplay base stop s [observe (sitePC base 95) (siteAt 95) (v26 + 8#64)] t96 := by
    have addr : effectiveAddress s (siteAt 95) = (v26 + 8#64) := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 95) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 95 pc (.Regidx 26) (.Regidx 5) 8 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 95 96 _ rfl] at path
    exact path
  have r96 : BodyReplay base stop t96 [mark base 96] t97 := by
    have h5 : t96.regs.get? .x5 = some word :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k96 rfl) 96 (read_put _ _ _)
      (.Regidx 5) (.Regidx 10) (72) word rfl h5
    rw [registerStep,fallPC,pc_add _ 96 97 _ rfl] at run
    exact run
  exact ⟨r95.append (r96),k97⟩

def memberAddressTrace (base : Address) := [mark base 100,
  mark base 101,
  mark base 102,
  mark base 103,
  mark base 104]

def memberAddressState (base v26 v21 : Address) (s : Machine) :=
  let t101 := advanceData s (sitePC base 101) .x17 12288
  let t102 := advanceData t101 (sitePC base 102) .x17 13408
  let t103 := advanceData t102 (sitePC base 103) .x5 (v26 + 13408)
  let t104 := advanceData t103 (sitePC base 104) .x6 (v21 <<< 3)
  let t105 := advanceData t104 (sitePC base 105) .x5 ((v26 + 13408) + (v21 <<< 3))
  t105

theorem memberAddress_run {p : Placement} {s : Machine} {base stop v26 v21 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 100))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg21 : s.regs.get? .x21 = some v21) :
    BodyReplay base stop s (memberAddressTrace base) (memberAddressState base v26 v21 s) ∧
      Kept s (memberAddressState base v26 v21 s) := by
  let t101 := advanceData s (sitePC base 101) .x17 12288
  let t102 := advanceData t101 (sitePC base 102) .x17 13408
  let t103 := advanceData t102 (sitePC base 103) .x5 (v26 + 13408)
  let t104 := advanceData t103 (sitePC base 104) .x6 (v21 <<< 3)
  let t105 := advanceData t104 (sitePC base 105) .x5 ((v26 + 13408) + (v21 <<< 3))
  have k101 : Kept s t101 := advance_kept (.refl s) _ _ _ rfl
  have k102 : Kept s t102 := advance_kept k101 _ _ _ rfl
  have k103 : Kept s t103 := advance_kept k102 _ _ _ rfl
  have k104 : Kept s t104 := advance_kept k103 _ _ _ rfl
  have k105 : Kept s t105 := advance_kept k104 _ _ _ rfl
  have r100 : BodyReplay base stop s [mark base 100] t101 := by
    have run := upper_register (region _ (.refl s) rfl) 100 pc
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 100 101 _ rfl] at run
    exact run
  have r101 : BodyReplay base stop t101 [mark base 101] t102 := by
    have h17 : t101.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k101 rfl) 101 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1120) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 101 102 _ rfl] at run
    exact run
  have r102 : BodyReplay base stop t102 [mark base 102] t103 := by
    have h26 : t102.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t102.regs.get? .x17 = some 13408 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k102 rfl) 102 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 5) v26 13408 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 102 103 _ rfl] at run
    exact run
  have r103 : BodyReplay base stop t103 [mark base 103] t104 := by
    have h21 : t103.regs.get? .x21 = some v21 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg21)))
    have run := shift_left_3 (region _ k103 rfl) 103 (read_put _ _ _)
      (.Regidx 21) (.Regidx 6) v21 rfl h21
    rw [registerStep,fallPC,pc_add _ 103 104 _ rfl] at run
    exact run
  have r104 : BodyReplay base stop t104 [mark base 104] t105 := by
    have h5 : t104.regs.get? .x5 = some (v26 + 13408) :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have h6 : t104.regs.get? .x6 = some (v21 <<< 3) :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k104 rfl) 104 (read_put _ _ _)
      (.Regidx 6) (.Regidx 5) (.Regidx 5) (v26 + 13408) (v21 <<< 3) rfl h5 h6
    rw [registerStep,fallPC,pc_add _ 104 105 _ rfl] at run
    exact run
  exact ⟨r100.append (r101.append (r102.append (r103.append (r104)))),k105⟩

def putMemberTrace (base v5 : Address) := [observe (sitePC base 105) (siteAt 105) (v5 + 0#64)]

def putMemberState (p : Placement) (base v5 v23 : Address) (s : Machine) :=
  let t106 := storedWord p base 105 s (v5 + 0#64) v23
  t106

theorem putMember_run {p : Placement} {s : Machine} {base stop v5 v23 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 105))
    (arg5 : s.regs.get? .x5 = some v5)
    (arg23 : s.regs.get? .x23 = some v23)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 105)) (v5 + 0#64) (p.physical (v5 + 0#64)))
    (aligned : (v5 + 0#64).toNat % 8 = 0) :
    BodyReplay base stop s (putMemberTrace base v5) (putMemberState p base v5 v23 s) := by
  let t106 := storedWord p base 105 s (v5 + 0#64) v23
  have r105 : BodyReplay base stop s [observe (sitePC base 105) (siteAt 105) (v5 + 0#64)] t106 := by
    have addr : effectiveAddress s (siteAt 105) = (v5 + 0#64) := by
      change (s.regs.get? .x5).getD 0 + 0#64 = _
      rw [arg5]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 105 pc (.Regidx 23) (.Regidx 5) 0 v5 v23 rfl arg5 arg23 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r105

def addedMemberTrace (base : Address) := [mark base 106]

def addedMemberState (base v21 : Address) (s : Machine) :=
  let t107 := advanceData s (sitePC base 107) .x21 (v21 + 1)
  t107

theorem addedMember_run {p : Placement} {s : Machine} {base stop v21 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 106))
    (arg21 : s.regs.get? .x21 = some v21) :
    BodyReplay base stop s (addedMemberTrace base) (addedMemberState base v21 s) ∧
      Kept s (addedMemberState base v21 s) := by
  let t107 := advanceData s (sitePC base 107) .x21 (v21 + 1)
  have k107 : Kept s t107 := advance_kept (.refl s) _ _ _ rfl
  have r106 : BodyReplay base stop s [mark base 106] t107 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 106 pc
      (.Regidx 21) (.Regidx 21) (1) v21 rfl arg21
    rw [registerStep,fallPC,pc_add _ 106 107 _ rfl] at run
    exact run
  exact ⟨r106,k107⟩

def endMembersTrace (base : Address) := [mark base 110]

def endMembersState (base : Address) (s : Machine) :=
  let t111 := branchState s (sitePC base 64)
  t111

theorem endMembers_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 110)) :
    BodyReplay base stop s (endMembersTrace base) (endMembersState base s) ∧
      Kept s (endMembersState base s) := by
  let t111 := branchState s (sitePC base 64)
  have k111 : Kept s t111 := kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl
  have r110 : BodyReplay base stop s [mark base 110] t111 := by
    have next := region _ (kept_put (.refl s) .nextPC (fallPC base 110) rfl) rfl
    exact jumpAt (region _ (.refl s) rfl) 110 64 pc (-152) rfl rfl next.compressed
  exact ⟨r110,k111⟩

end Discv5.OnFindNode.RISCV64
