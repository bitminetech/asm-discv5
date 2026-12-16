import ImportedProofs.Discv5PacketEncode.RISCV64GuardFetch

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


variable {u : Machine} {i' : Input}

private theorem preflight_fetches {flag n message cap : Address}
    : fetches (preflightTrace linked base s flag n message cap) =
      fetches (preflightTrace linked base u flag n message cap) := by
  cases h : authWord flag n with
  | none =>
    simp only [preflightTrace,h]
    exact auth_fetches flag n
  | some len =>
    simp only [preflightTrace,h,fetches_append]
    exact congrArg₂ List.append (auth_fetches flag n) (sizing_fetches flag len message cap)

private theorem spill_fetches (n : Nat) :
    fetches (spillTrace linked p s base n) = fetches (spillTrace linked p u base n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spillTrace,spillTrace]
    split
    · rw [fetches_append,fetches_append,ih]; rfl
    · exact ih

theorem check_fetches
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size) :
    fetches (checkTrace linked p base l s i) = fetches (checkTrace linked p base l u i') := by
  rw [checkTrace,checkTrace,fetches_append,fetches_append]
  refine congrArg₂ List.append ?_ ?_
  · simp only [flag,entryTrace,fetches_append]
    refine congrArg₂ List.append ?_ ?_
    · rw [spill_fetches (s := s) (u := u)]; rfl
    · simp only [fetches,inputTrace,List.map_cons,List.map_nil]
  · rw [flag,message]
    exact preflight_fetches

end Discv5.PacketEncode.RISCV64
