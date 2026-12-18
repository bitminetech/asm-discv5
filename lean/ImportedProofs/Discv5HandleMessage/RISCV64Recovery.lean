import ImportedProofs.Discv5HandleMessage.RISCV64Departure

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

variable {h : Handler} {v : Machine} {g : Service (HandlerTrace h)} {e : HandlerTrace h}

theorem Departure.recover (before : Departure p base code initial t h)
    (region : RegionReady p v base (link initial))
    (cert : Certified p code t g) (ready : g.entry) (path : g.run e v) :
    let z := joinState base v h
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    BodyReplay base (link initial) v (joinTrace base h) z ∧
    z.mem = v.mem ∧ Restorable p base code initial z := by
  obtain ⟨result,safe,isolated,effects,go,_,pc,sp,regs,memory,shield⟩ :=
    after_handler cert ready path before.back region
  exact ⟨result,safe,isolated,effects,go,memory,pc,before.saved.trans ⟨shield⟩,
    sp.trans before.stack,regs.trans before.fixed⟩

theorem service_returns (cert : Certified p code t g) (ready : g.entry) :
    g.bound ∧ (∃ e v, g.run e v) ∧
    ∀ e v, g.run e v → OnPing.RISCV64.Returned t v := by
  obtain ⟨run,bound⟩ := cert.terminates ready
  exact ⟨bound,run,fun e v path => (cert.check ready e v path).2.2.2.2.1⟩

end Discv5.HandleMessage.RISCV64
