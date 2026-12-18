import ImportedProofs.Discv5HandleMessage.RISCV64Branch

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 480000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode.RISCV64 (fixedRegs)
variable {v : Machine} {h : Handler} {code : Address → Prop}

theorem join_frame (v : Machine) (h : Handler) :
    let z := joinState base v h
    z.regs.get? .x2 = v.regs.get? .x2 ∧ fixedRegs z = fixedRegs v ∧ z.mem = v.mem := by
  cases h <;> refine ⟨?_,Prod.ext ?_ ?_,rfl⟩ <;>
    simp (disch := decide) only [joinState,branchState,fixedRegs,read_put_other]

theorem after_handler {g : Service (HandlerTrace h)}
    (cert : Certified p code s g) (ready : g.entry)
    {e : HandlerTrace h} (path : g.run e v)
    (back : link s = sitePC base (resume h))
    (region : RegionReady p v base stop) :
    let z := joinState base v h
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    BodyReplay base stop v (joinTrace base h) z ∧ (joinTrace base h).length ≤ 1 ∧
    z.regs.get? .PC = some (sitePC base 95) ∧ z.regs.get? .x2 = s.regs.get? .x2 ∧ fixedRegs z = fixedRegs s ∧
    z.mem = v.mem ∧ (∀ q, code q → (ramView p z).read8 q = (ramView p s).read8 q) := by
  obtain ⟨result,safe,race,effects,abi,same⟩ := cert.check ready _ _ path
  have pc := abi.pc.trans (congrArg some back)
  obtain ⟨replay,_⟩ := join_run h region pc
  have cursor : (joinState base v h).regs.get? .PC = some (sitePC base 95) := by
    cases h <;> first | exact pc | exact read_put _ _ _
  obtain ⟨stack,fixed,bytes⟩ := join_frame (base := base) v h
  refine ⟨result,safe,race,effects,replay,join_bound _ _,cursor,stack.trans abi.sp,
    fixed.trans abi.fixed,bytes,?_⟩
  intro q hit
  have atByte : (ramView p (joinState base v h)).read8 q = (ramView p v).read8 q := by
    cases h <;> rfl
  exact atByte.trans (same q hit)

end Discv5.HandleMessage.RISCV64
