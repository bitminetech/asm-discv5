import ImportedProofs.Discv5OnHandshake.RISCV64Transfer

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def launch (base : Address) (port : Port) (s : Machine) : Machine :=
  called s (childPC base (targetChild port)) (sitePC base (resumeSite port))

def branchTrace (base : Address) (port : Port) : List Access :=
  [mark base (jumpSite port)]

theorem launched {p : Placement} {base stop : Address} {s : Machine} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (port : Port)
    (pc : s.regs.get? .PC = some (sitePC base (jumpSite port)))
    (valid : Sail.BitVec.access (childPC base (targetChild port)) 0 = 0#1) :
    BodyReplay base stop s (branchTrace base port)
      (launch base port s) := by
  cases port with
  | probe => exact challenge_find_jump region pc valid
  | decode => exact enr_decode_jump region pc valid
  | equal => exact equal_jump region pc valid
  | node => exact node_find_jump region pc valid
  | verify => exact id_verify_jump region pc valid
  | sender => exact first_copy_jump region pc valid
  | recipient => exact second_copy_jump region pc valid
  | derive => exact derive_keys_jump region pc valid
  | openMessage => exact message_decrypt_jump region pc valid
  | put => exact session_put_jump region pc valid
  | add => exact node_add_jump region pc valid
  | dispatch => exact handle_message_jump region pc valid

theorem launch_args {base : Address} {q : Pointers} {s : Machine} {port : Port}
    (h : InPlace q s port) :
    InPlace q (launch base port s) port := by
  rcases h with ⟨ctx,args⟩
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · simpa (disch := decide) only [launch,called,read_put_other] using ctx.work
  · simpa (disch := decide) only [launch,called,read_put_other] using ctx.state
  · simpa (disch := decide) only [launch,called,read_put_other] using ctx.slot
  · simpa (disch := decide) only [launch,called,read_put_other] using ctx.key
  · simpa (disch := decide) only [launch,called,read_put_other] using ctx.flag
  · simpa (disch := decide) only [launch,called,read_put_other] using ctx.sender
  · simpa (disch := decide) only [launch,called,Arguments,actual,read_put_other] using args

theorem invoke {p : Placement} {base stop : Address} {s : Machine} {q : Pointers} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (port : Port)
    (pc : s.regs.get? .PC = some (sitePC base (entrySite port)))
    (h : Before q s port)
    (valid : Sail.BitVec.access (childPC base (targetChild port)) 0 = 0#1) :
    let u := prepare base q s port
    let t := launch base port u
    BodyReplay base stop s (prepareTrace base port ++ branchTrace base port) t ∧
    InPlace q t port ∧
    t.regs.get? .PC = some (childPC base (targetChild port)) ∧
    t.regs.get? .x1 = some (sitePC base (resumeSite port)) ∧
    t.mem = s.mem ∧ Kept s t := by
  obtain ⟨args,jump,memory,stable,placed⟩ := preparation region port pc h
  have allow := fun t (k : Kept (prepare base q s port) t) (mem : t.mem = (prepare base q s port).mem) =>
    region t (stable.trans k) (mem.trans memory)
  have transfer := launched allow port jump valid
  refine ⟨args.append transfer,launch_args placed,read_put _ _ _,?_,memory,?_⟩
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact kept_put (kept_put (kept_put stable .nextPC _ rfl) .x1 _ rfl) .PC _ rfl

end Discv5.OnHandshake.RISCV64
