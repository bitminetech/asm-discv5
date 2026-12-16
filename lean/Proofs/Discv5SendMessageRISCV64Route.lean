import Proofs.Discv5SendMessageRISCV64Session

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.RISCV64 (put_replace)

theorem jump_register_zero {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (imm : BitVec 21) (op : (siteAt i).scalar = .JAL (imm, .Regidx 0))
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC base i)) =
      .ok true (put s .nextPC (fallPC base i)))
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (branchState s (sitePC base i + imm.signExtend 64)) := by
  let ready := put s .nextPC (fallPC base i)
  let target := sitePC base i + imm.signExtend 64
  have pc : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have next : ready.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  have grant := permit_jump ready target aligned zca
  change (jump_to (sitePC base i + sign_extend (m := 64) imm)).run ready = _ at grant
  have zeroWrite (m : Machine) : (wX_bits (.Regidx 0) (fallPC base i)).run m = .ok () m := rfl
  have changePC : put ready .nextPC target = put s .nextPC target :=
    put_replace s .nextPC (fallPC base i) target
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
    rw [op]
    change (execute_JAL imm (.Regidx 0)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read ready .PC _ pc, run_read ready .nextPC _ next,
      grant, zeroWrite, changePC]
  exact retire_at entry i atPC effect (read_put _ _ _)

def matchedTrace (base : Address) :=
  [mark base 48,mark base 49,mark base 50,mark base 51,mark base 52]

def matched (base slot work : Address) (s : Machine) :=
  let a := advanceData s (sitePC base 49) .x23 (slot+72)
  let b := advanceData a (sitePC base 50) .x17 4096
  let c := advanceData b (sitePC base 51) .x17 5472
  let d := advanceData c (sitePC base 52) .x24 (work+5472)
  branchState d (sitePC base 80)

theorem matched_run {p : Placement} {s : Machine} {base stop slot work : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 48))
    (session : s.regs.get? .x19 = some slot)
    (scratch : s.regs.get? .x26 = some work) :
    BodyReplay base stop s (matchedTrace base) (matched base slot work s) ∧
    Kept s (matched base slot work s) ∧
    (matched base slot work s).regs.get? .PC = some (sitePC base 80) := by
  let a := advanceData s (sitePC base 49) .x23 (slot+72)
  let b := advanceData a (sitePC base 50) .x17 4096
  let c := advanceData b (sitePC base 51) .x17 5472
  let d := advanceData c (sitePC base 52) .x24 (work+5472)
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have kc : Kept s c := advance_kept kb _ _ _ rfl
  have kd : Kept s d := advance_kept kc _ _ _ rfl
  have r48 : BodyReplay base stop s [mark base 48] a := by
    have run := add_register_immediate (region _ (.refl s) rfl) 48 pc
      (.Regidx 19) (.Regidx 23) 72 slot rfl session
    rw [registerStep,fallPC,pc_add _ 48 49 _ rfl] at run
    exact run
  have r49 := load_upper (region _ ka rfl) 49 50 (read_put _ _ _) 4096 (fun _ => rfl) rfl rfl
  have r50 : BodyReplay base stop b [mark base 50] c := by
    have reg : b.regs.get? .x17 = some 4096 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ kb rfl) 50 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 1376 4096 rfl reg
    rw [registerStep,fallPC,pc_add _ 50 51 _ rfl] at run
    exact run
  have r51 : BodyReplay base stop c [mark base 51] d := by
    have val : c.regs.get? .x17 = some 5472 := advance_value _ _ _ _ (by decide)
    have addr : c.regs.get? .x26 = some work := by
      unfold c b a
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact scratch
    have run := add_registers (region _ kc rfl) 51 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 24) work 5472 rfl addr val
    rw [registerStep,fallPC,pc_add _ 51 52 _ rfl] at run
    exact run
  have edge : sitePC base 52 + (86 : BitVec 21).signExtend 64 = sitePC base 80 :=
    pc_add base 52 80 _ rfl
  have pre := region _ (kept_put kd .nextPC (fallPC base 52) rfl) rfl
  have r52 := jump_register_zero (region d kd rfl) 52 (read_put _ _ _) 86 rfl pre.compressed
    (by rw [edge]; exact site_even pre 80)
  rw [edge] at r52
  exact ⟨r48.append (r49.append (r50.append (r51.append r52))),
    kept_put (kept_put kd .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩

def unmatchedTrace (base : Address) :=
  [mark base 76,mark base 77,mark base 78,mark base 79]

def unmatched (base work data : Address) (s : Machine) :=
  let a := advanceData s (sitePC base 77) .x17 12288
  let b := advanceData a (sitePC base 78) .x17 13064
  let c := advanceData b (sitePC base 79) .x23 (work+13064)
  advanceData c (sitePC base 80) .x24 data

theorem unmatched_run {p : Placement} {s : Machine} {base stop work data : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 76))
    (scratch : s.regs.get? .x26 = some work) (buf : s.regs.get? .x22 = some data) :
    BodyReplay base stop s (unmatchedTrace base) (unmatched base work data s) ∧
    Kept s (unmatched base work data s) ∧
    (unmatched base work data s).regs.get? .PC = some (sitePC base 80) := by
  let a := advanceData s (sitePC base 77) .x17 12288
  let b := advanceData a (sitePC base 78) .x17 13064
  let c := advanceData b (sitePC base 79) .x23 (work+13064)
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have kc : Kept s c := advance_kept kb _ _ _ rfl
  have r76 := load_upper (region _ (.refl s) rfl) 76 77 pc 12288 (fun _ => rfl) rfl rfl
  have r77 : BodyReplay base stop a [mark base 77] b := by
    have reg : a.regs.get? .x17 = some 12288 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ ka rfl) 77 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 776 12288 rfl reg
    rw [registerStep,fallPC,pc_add _ 77 78 _ rfl] at run
    exact run
  have r78 : BodyReplay base stop b [mark base 78] c := by
    have val : b.regs.get? .x17 = some 13064 := advance_value _ _ _ _ (by decide)
    have addr : b.regs.get? .x26 = some work := by
      unfold b a
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact scratch
    have run := add_registers (region _ kb rfl) 78 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 23) work 13064 rfl addr val
    rw [registerStep,fallPC,pc_add _ 78 79 _ rfl] at run
    exact run
  have r79 : BodyReplay base stop c [mark base 79] (unmatched base work data s) := by
    have val : c.regs.get? .x22 = some data := by
      unfold c b a
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact buf
    have run := move_register (region _ kc rfl) 79 (read_put _ _ _) (.Regidx 22) (.Regidx 24) data rfl val
    rw [registerStep,fallPC,pc_add _ 79 80 _ rfl] at run
    exact run
  exact ⟨r76.append (r77.append (r78.append r79)),advance_kept kc _ _ _ rfl,read_put _ _ _⟩

end Discv5.SendMessage.RISCV64
