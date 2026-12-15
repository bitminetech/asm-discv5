import ImportedProofs.Discv5ENRDecode.RISCV64.PointStage
import Proofs.Discv5IDVerifyRISCV64HashPermissions
import Proofs.Discv5IDVerifyRISCV64HashCopyLoader

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace HashCall

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64
  (NativeEntry HashSchedule HashNativeRun HashReturn wrapperStack wrapperFrame hashReference hashMessage
    wrappedAddress hashObservations digestArgsBlock restoreBlock prefixBlock)
open Discv5.IDVerify.RISCV64
  (hashLayout hashPeer hashCallView hashCallMemory hashSetupSteps peerWindow peerWindow_length)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Rlp.Reference.Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {kind : Discv5.Hash.RISCV64.LinkedImage} {place : Placement}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}

open Crypto.Keccak256.RISCV64 (callCode body)

def binding : LinkedImage → Discv5.Hash.RISCV64.LinkedImage
  | .runner => .runner
  | .node => .node

theorem bound_hash (linked : LinkedImage) : hashAddress linked = wrappedAddress (binding linked) := by
  cases linked <;> rfl

theorem bound_copy (linked : LinkedImage) :
    copyAddress linked = Discv5.Hash.RISCV64.destination (binding linked) .copy := by
  cases linked <;> rfl

def digestSteps (s : CPU) := (callCode body (hashMessage s).bytes).length

def cost (kind : Discv5.Hash.RISCV64.LinkedImage) (s : CPU) : Nat :=
  hashSetupSteps kind s + digestSteps s + (restoreBlock kind).length + 1

def schedule (kind : Discv5.Hash.RISCV64.LinkedImage) (s : CPU)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) : HashSchedule layout ram kind s :=
  let prior := Discv5.IDVerify.RISCV64.hashScheduleAt kind s env tick
  let restore := tick + hashSetupSteps kind s + digestSteps s
  { prior with finish := {
      resume := none
      restore := peerWindow env restore (restoreBlock kind).length
      restoreLength := peerWindow_length ..
      ret := env (restore + (restoreBlock kind).length) } }

private theorem join_window {α : Type} {env : Nat → α} {tick first next second : Nat}
    (follows : next = tick + first) :
    peerWindow env tick first ++ peerWindow env next second = peerWindow env tick (first + second) :=
  follows ▸ Discv5.IDVerify.RISCV64.peerWindow_append env tick first second

theorem contiguous (kind : Discv5.Hash.RISCV64.LinkedImage) (s : CPU)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) :
    let sched := schedule kind s env tick
    sched.setup.prologue ++ [sched.setup.enterCopy] ++ sched.setup.copy ++ sched.setup.args ++
      [sched.setup.selector] ++ [sched.setup.enterDigest] ++ (List.range (digestSteps s)).map sched.keccak ++
      sched.finish.restore ++ [sched.finish.ret] = peerWindow env tick (cost kind s) := by
  have middle : (List.range (digestSteps s)).map (schedule kind s env tick).keccak =
      peerWindow env (tick + hashSetupSteps kind s) (digestSteps s) := by
    simp [schedule, Discv5.IDVerify.RISCV64.hashScheduleAt, peerWindow, List.range'_eq_map_range,
      Function.comp_def]
  dsimp only
  rw [middle]
  let first := (prefixBlock kind).length
  let n := 7 * (s.reg 11).toNat + 2
  let args := (digestArgsBlock kind).length
  let last := (restoreBlock kind).length
  change peerWindow env tick first ++ [env (tick + first)] ++ peerWindow env (tick + first + 1) n ++
    peerWindow env (tick + first + 1 + n) args ++ [env (tick + first + 1 + n + args)] ++
    [env (tick + first + 1 + n + args + 1)] ++ _ ++
    peerWindow env (tick + hashSetupSteps kind s + digestSteps s) last ++
    [env (tick + hashSetupSteps kind s + digestSteps s + last)] = _
  simp only [cost, hashSetupSteps, first, last, args, n, ← Discv5.IDVerify.RISCV64.peerWindow_one env]
  repeat rw [join_window] <;> try omega

end HashCall

end Discv5.ENRDecode.RISCV64
