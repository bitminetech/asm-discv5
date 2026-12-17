import Proofs.Discv5OnPongRISCV64InputTests
namespace Discv5.OnPong.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readSizeTrace (base v26 : Address) := [observe (sitePC base 15) (siteAt 15) (v26 + 72#64)]

def readSizeState (base word : Address) (s : Machine) :=
  let t16 := advanceData s (sitePC base 16) .x5 word
  t16

theorem readSize_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 15))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 72#64))
    (data : mappedBytes (view p s) (v26 + 72#64) 8 = word) :
    BodyReplay base stop s (readSizeTrace base v26) (readSizeState base word s) ∧
      Kept s (readSizeState base word s) := by
  let t16 := advanceData s (sitePC base 16) .x5 word
  have k16 : Kept s t16 := advance_kept (.refl s) _ _ _ rfl
  have r15 : BodyReplay base stop s [observe (sitePC base 15) (siteAt 15) (v26 + 72#64)] t16 := by
    have addr : effectiveAddress s (siteAt 15) = (v26 + 72#64) := by
      change (s.regs.get? .x26).getD 0 + 72#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 15) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 15 pc (.Regidx 26) (.Regidx 5) 72 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (72 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 15 16 _ rfl] at path
    exact path
  exact ⟨r15,k16⟩

def takeSeqTrace (base : Address) := [mark base 24]

def takeSeqState (base v10 : Address) (s : Machine) :=
  let t25 := advanceData s (sitePC base 25) .x18 v10
  t25

theorem takeSeq_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (takeSeqTrace base) (takeSeqState base v10 s) ∧
      Kept s (takeSeqState base v10 s) := by
  let t25 := advanceData s (sitePC base 25) .x18 v10
  have k25 : Kept s t25 := advance_kept (.refl s) _ _ _ rfl
  have r24 : BodyReplay base stop s [mark base 24] t25 := by
    have run := move_register (region _ (.refl s) rfl) 24 pc
      (.Regidx 10) (.Regidx 18) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 24 25 _ rfl] at run
    exact run
  exact ⟨r24,k25⟩

def takeRequestTrace (base : Address) := [mark base 34]

def takeRequestState (base v10 : Address) (s : Machine) :=
  let t35 := advanceData s (sitePC base 35) .x9 v10
  t35

theorem takeRequest_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (takeRequestTrace base) (takeRequestState base v10 s) ∧
      Kept s (takeRequestState base v10 s) := by
  let t35 := advanceData s (sitePC base 35) .x9 v10
  have k35 : Kept s t35 := advance_kept (.refl s) _ _ _ rfl
  have r34 : BodyReplay base stop s [mark base 34] t35 := by
    have run := move_register (region _ (.refl s) rfl) 34 pc
      (.Regidx 10) (.Regidx 9) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  exact ⟨r34,k35⟩

def readKindTrace (base v10 : Address) := [mark base 39,
  observe (sitePC base 40) (siteAt 40) (v10 + 0#64)]

def readKindState (base v10 word : Address) (s : Machine) :=
  let t40 := advanceData s (sitePC base 40) .x21 v10
  let t41 := advanceData t40 (sitePC base 41) .x5 word
  t41

theorem readKind_run {p : Placement} {s : Machine} {base stop v10 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 39))
    (arg10 : s.regs.get? .x10 = some v10)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v10 + 0#64))
    (data : mappedBytes (view p s) (v10 + 0#64) 8 = word) :
    BodyReplay base stop s (readKindTrace base v10) (readKindState base v10 word s) ∧
      Kept s (readKindState base v10 word s) := by
  let t40 := advanceData s (sitePC base 40) .x21 v10
  let t41 := advanceData t40 (sitePC base 41) .x5 word
  have k40 : Kept s t40 := advance_kept (.refl s) _ _ _ rfl
  have k41 : Kept s t41 := advance_kept k40 _ _ _ rfl
  have r39 : BodyReplay base stop s [mark base 39] t40 := by
    have run := move_register (region _ (.refl s) rfl) 39 pc
      (.Regidx 10) (.Regidx 21) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have r40 : BodyReplay base stop t40 [observe (sitePC base 40) (siteAt 40) (v10 + 0#64)] t41 := by
    have h21 : t40.regs.get? .x21 = some v10 :=
      (advance_here _ _ _ _ (by decide))
    have addr : effectiveAddress t40 (siteAt 40) = (v10 + 0#64) := by
      change (t40.regs.get? .x21).getD 0 + 0#64 = _
      rw [h21]
      rfl
    have input := grant _ (kept_put k40 .nextPC (fallPC base 40) rfl) rfl
    have path := load_dword (region _ k40 rfl) 40 (read_put _ _ _) (.Regidx 21) (.Regidx 5) 0 v10 rfl h21 input
    have loaded : mappedBytes (view p t40) (v10 + (0 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 40 41 _ rfl] at path
    exact path
  exact ⟨r39.append (r40),k41⟩

def readSizeIPTrace (base v21 : Address) := [observe (sitePC base 43) (siteAt 43) (v21 + 16#64)]

def readSizeIPState (base word : Address) (s : Machine) :=
  let t44 := advanceData s (sitePC base 44) .x22 word
  t44

theorem readSizeIP_run {p : Placement} {s : Machine} {base stop v21 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 43))
    (arg21 : s.regs.get? .x21 = some v21)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v21 + 16#64))
    (data : mappedBytes (view p s) (v21 + 16#64) 8 = word) :
    BodyReplay base stop s (readSizeIPTrace base v21) (readSizeIPState base word s) ∧
      Kept s (readSizeIPState base word s) := by
  let t44 := advanceData s (sitePC base 44) .x22 word
  have k44 : Kept s t44 := advance_kept (.refl s) _ _ _ rfl
  have r43 : BodyReplay base stop s [observe (sitePC base 43) (siteAt 43) (v21 + 16#64)] t44 := by
    have addr : effectiveAddress s (siteAt 43) = (v21 + 16#64) := by
      change (s.regs.get? .x21).getD 0 + 16#64 = _
      rw [arg21]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 43) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 43 pc (.Regidx 21) (.Regidx 22) 16 v21 rfl arg21 input
    have loaded : mappedBytes (view p s) (v21 + (16 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 43 44 _ rfl] at path
    exact path
  exact ⟨r43,k44⟩

def takePortTrace (base : Address) := [mark base 55]

def takePortState (base v10 : Address) (s : Machine) :=
  let t56 := advanceData s (sitePC base 56) .x23 v10
  t56

theorem takePort_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 55))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (takePortTrace base) (takePortState base v10 s) ∧
      Kept s (takePortState base v10 s) := by
  let t56 := advanceData s (sitePC base 56) .x23 v10
  have k56 : Kept s t56 := advance_kept (.refl s) _ _ _ rfl
  have r55 : BodyReplay base stop s [mark base 55] t56 := by
    have run := move_register (region _ (.refl s) rfl) 55 pc
      (.Regidx 10) (.Regidx 23) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  exact ⟨r55,k56⟩

def takeActionTrace (base : Address) := [mark base 63]

def takeActionState (base v10 : Address) (s : Machine) :=
  let t64 := advanceData s (sitePC base 64) .x20 v10
  t64

theorem takeAction_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 63))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (takeActionTrace base) (takeActionState base v10 s) ∧
      Kept s (takeActionState base v10 s) := by
  let t64 := advanceData s (sitePC base 64) .x20 v10
  have k64 : Kept s t64 := advance_kept (.refl s) _ _ _ rfl
  have r63 : BodyReplay base stop s [mark base 63] t64 := by
    have run := move_register (region _ (.refl s) rfl) 63 pc
      (.Regidx 10) (.Regidx 20) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 63 64 _ rfl] at run
    exact run
  exact ⟨r63,k64⟩

def portWriteTrace (base v20 : Address) := [observe (sitePC base 64) (siteAt 64) (v20 + 16#64)]

def portWriteState (p : Placement) (base v20 v23 : Address) (s : Machine) :=
  let t65 := storedWord p base 64 s (v20 + 16#64) v23
  t65

theorem portWrite_run {p : Placement} {s : Machine} {base stop v20 v23 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 64))
    (arg20 : s.regs.get? .x20 = some v20)
    (arg23 : s.regs.get? .x23 = some v23)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 64)) (v20 + 16#64) (p.physical (v20 + 16#64)))
    (aligned : (v20 + 16#64).toNat % 8 = 0) :
    BodyReplay base stop s (portWriteTrace base v20) (portWriteState p base v20 v23 s) := by
  let t65 := storedWord p base 64 s (v20 + 16#64) v23
  have r64 : BodyReplay base stop s [observe (sitePC base 64) (siteAt 64) (v20 + 16#64)] t65 := by
    have addr : effectiveAddress s (siteAt 64) = (v20 + 16#64) := by
      change (s.regs.get? .x20).getD 0 + 16#64 = _
      rw [arg20]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 64 pc (.Regidx 23) (.Regidx 20) 16 v20 v23 rfl arg20 arg23 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r64

def versionsTrace (base : Address) := [mark base 65]

def versionsState (base : Address) (s : Machine) :=
  let t66 := advanceData s (sitePC base 66) .x5 4
  t66

theorem versions_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 65)) :
    BodyReplay base stop s (versionsTrace base) (versionsState base s) ∧
      Kept s (versionsState base s) := by
  let t66 := advanceData s (sitePC base 66) .x5 4
  have k66 : Kept s t66 := advance_kept (.refl s) _ _ _ rfl
  have r65 : BodyReplay base stop s [mark base 65] t66 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 65 pc
      (.Regidx 0) (.Regidx 5) (4) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 65 66 _ rfl] at run
    exact run
  exact ⟨r65,k66⟩

def versionWriteTrace (base v20 : Address) := [observe (sitePC base 69) (siteAt 69) (v20 + 24#64)]

def versionWriteState (p : Placement) (base v20 v5 : Address) (s : Machine) :=
  let t70 := storedWord p base 69 s (v20 + 24#64) v5
  t70

theorem versionWrite_run {p : Placement} {s : Machine} {base stop v20 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 69))
    (arg20 : s.regs.get? .x20 = some v20)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 69)) (v20 + 24#64) (p.physical (v20 + 24#64)))
    (aligned : (v20 + 24#64).toNat % 8 = 0) :
    BodyReplay base stop s (versionWriteTrace base v20) (versionWriteState p base v20 v5 s) := by
  let t70 := storedWord p base 69 s (v20 + 24#64) v5
  have r69 : BodyReplay base stop s [observe (sitePC base 69) (siteAt 69) (v20 + 24#64)] t70 := by
    have addr : effectiveAddress s (siteAt 69) = (v20 + 24#64) := by
      change (s.regs.get? .x20).getD 0 + 24#64 = _
      rw [arg20]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 69 pc (.Regidx 5) (.Regidx 20) 24 v20 v5 rfl arg20 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r69

def ipStartTrace (base : Address) := [mark base 70]

def ipStartState (base v20 : Address) (s : Machine) :=
  let t71 := advanceData s (sitePC base 71) .x10 (v20 + 32)
  t71

theorem ipStart_run {p : Placement} {s : Machine} {base stop v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 70))
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (ipStartTrace base) (ipStartState base v20 s) ∧
      Kept s (ipStartState base v20 s) := by
  let t71 := advanceData s (sitePC base 71) .x10 (v20 + 32)
  have k71 : Kept s t71 := advance_kept (.refl s) _ _ _ rfl
  have r70 : BodyReplay base stop s [mark base 70] t71 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 70 pc
      (.Regidx 20) (.Regidx 10) (32) v20 rfl arg20
    rw [registerStep,fallPC,pc_add _ 70 71 _ rfl] at run
    exact run
  exact ⟨r70,k71⟩

def readOffsetTrace (base v21 : Address) := [observe (sitePC base 71) (siteAt 71) (v21 + 8#64)]

def readOffsetState (base word : Address) (s : Machine) :=
  let t72 := advanceData s (sitePC base 72) .x11 word
  t72

theorem readOffset_run {p : Placement} {s : Machine} {base stop v21 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 71))
    (arg21 : s.regs.get? .x21 = some v21)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v21 + 8#64))
    (data : mappedBytes (view p s) (v21 + 8#64) 8 = word) :
    BodyReplay base stop s (readOffsetTrace base v21) (readOffsetState base word s) ∧
      Kept s (readOffsetState base word s) := by
  let t72 := advanceData s (sitePC base 72) .x11 word
  have k72 : Kept s t72 := advance_kept (.refl s) _ _ _ rfl
  have r71 : BodyReplay base stop s [observe (sitePC base 71) (siteAt 71) (v21 + 8#64)] t72 := by
    have addr : effectiveAddress s (siteAt 71) = (v21 + 8#64) := by
      change (s.regs.get? .x21).getD 0 + 8#64 = _
      rw [arg21]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 71) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 71 pc (.Regidx 21) (.Regidx 11) 8 v21 rfl arg21 input
    have loaded : mappedBytes (view p s) (v21 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 71 72 _ rfl] at path
    exact path
  exact ⟨r71,k72⟩

def ipOriginTrace (base : Address) := [mark base 72,
  mark base 73,
  mark base 74,
  mark base 75]

def ipOriginState (base v11 v26 : Address) (s : Machine) :=
  let t73 := advanceData s (sitePC base 73) .x17 8192
  let t74 := advanceData t73 (sitePC base 74) .x17 9408
  let t75 := advanceData t74 (sitePC base 75) .x11 (v11 + 9408)
  let t76 := advanceData t75 (sitePC base 76) .x11 ((v11 + 9408) + v26)
  t76

theorem ipOrigin_run {p : Placement} {s : Machine} {base stop v11 v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 72))
    (arg11 : s.regs.get? .x11 = some v11)
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (ipOriginTrace base) (ipOriginState base v11 v26 s) ∧
      Kept s (ipOriginState base v11 v26 s) := by
  let t73 := advanceData s (sitePC base 73) .x17 8192
  let t74 := advanceData t73 (sitePC base 74) .x17 9408
  let t75 := advanceData t74 (sitePC base 75) .x11 (v11 + 9408)
  let t76 := advanceData t75 (sitePC base 76) .x11 ((v11 + 9408) + v26)
  have k73 : Kept s t73 := advance_kept (.refl s) _ _ _ rfl
  have k74 : Kept s t74 := advance_kept k73 _ _ _ rfl
  have k75 : Kept s t75 := advance_kept k74 _ _ _ rfl
  have k76 : Kept s t76 := advance_kept k75 _ _ _ rfl
  have r72 : BodyReplay base stop s [mark base 72] t73 := by
    have run := upper_register (region _ (.refl s) rfl) 72 pc
      2 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 72 73 _ rfl] at run
    exact run
  have r73 : BodyReplay base stop t73 [mark base 73] t74 := by
    have h17 : t73.regs.get? .x17 = some 8192 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k73 rfl) 73 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1216) 8192 rfl h17
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  have r74 : BodyReplay base stop t74 [mark base 74] t75 := by
    have h11 : t74.regs.get? .x11 = some v11 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg11))
    have h17 : t74.regs.get? .x17 = some 9408 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k74 rfl) 74 (read_put _ _ _)
      (.Regidx 17) (.Regidx 11) (.Regidx 11) v11 9408 rfl h11 h17
    rw [registerStep,fallPC,pc_add _ 74 75 _ rfl] at run
    exact run
  have r75 : BodyReplay base stop t75 [mark base 75] t76 := by
    have h11 : t75.regs.get? .x11 = some (v11 + 9408) :=
      (advance_here _ _ _ _ (by decide))
    have h26 : t75.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))
    have run := add_registers (region _ k75 rfl) 75 (read_put _ _ _)
      (.Regidx 26) (.Regidx 11) (.Regidx 11) (v11 + 9408) v26 rfl h11 h26
    rw [registerStep,fallPC,pc_add _ 75 76 _ rfl] at run
    exact run
  exact ⟨r72.append (r73.append (r74.append (r75))),k76⟩

def selectPeerTrace (base v10 : Address) := [mark base 90,
  observe (sitePC base 91) (siteAt 91) (v10 + 112#64)]

def selectPeerState (base v10 word : Address) (s : Machine) :=
  let t91 := advanceData s (sitePC base 91) .x19 v10
  let t92 := advanceData t91 (sitePC base 92) .x5 word
  t92

theorem selectPeer_run {p : Placement} {s : Machine} {base stop v10 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 90))
    (arg10 : s.regs.get? .x10 = some v10)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v10 + 112#64))
    (data : mappedBytes (view p s) (v10 + 112#64) 8 = word) :
    BodyReplay base stop s (selectPeerTrace base v10) (selectPeerState base v10 word s) ∧
      Kept s (selectPeerState base v10 word s) := by
  let t91 := advanceData s (sitePC base 91) .x19 v10
  let t92 := advanceData t91 (sitePC base 92) .x5 word
  have k91 : Kept s t91 := advance_kept (.refl s) _ _ _ rfl
  have k92 : Kept s t92 := advance_kept k91 _ _ _ rfl
  have r90 : BodyReplay base stop s [mark base 90] t91 := by
    have run := move_register (region _ (.refl s) rfl) 90 pc
      (.Regidx 10) (.Regidx 19) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 90 91 _ rfl] at run
    exact run
  have r91 : BodyReplay base stop t91 [observe (sitePC base 91) (siteAt 91) (v10 + 112#64)] t92 := by
    have h19 : t91.regs.get? .x19 = some v10 :=
      (advance_here _ _ _ _ (by decide))
    have addr : effectiveAddress t91 (siteAt 91) = (v10 + 112#64) := by
      change (t91.regs.get? .x19).getD 0 + 112#64 = _
      rw [h19]
      rfl
    have input := grant _ (kept_put k91 .nextPC (fallPC base 91) rfl) rfl
    have path := load_dword (region _ k91 rfl) 91 (read_put _ _ _) (.Regidx 19) (.Regidx 5) 112 v10 rfl h19 input
    have loaded : mappedBytes (view p t91) (v10 + (112 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 91 92 _ rfl] at path
    exact path
  exact ⟨r90.append (r91),k92⟩

end Discv5.OnPong.RISCV64
