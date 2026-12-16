import ImportedProofs.Discv5PacketEncode.ARM64HeaderFetch

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


variable {i' : Input} {a' : Authdata} {t u v : State}

theorem SupplyBlock.fetches_eq {j e d}
    (left : SupplyBlock base p calls l f i a j s e t)
    (right : SupplyBlock base p calls l f i' a' j u d v) :
    fetches e.localOps = fetches d.localOps := by
  rw [left.ops,right.ops]
  have place := left.pc.pc.trans right.pc.pc.symm
  cases s; cases u; dsimp only at place; cases place
  cases j <;>
    simp only [supplyOps,fetches,List.map_append,aadListTrace,plainListTrace,maskListTrace,
      toMaskTrace,wireListTrace,fieldSetupTrace,fromMaskTrace,sealedTrace,
      List.map_cons,List.map_nil] <;> rfl

theorem DecisionRun.fetches_eq {xs ys}
    (flag : i.flag = i'.flag)
    (left : DecisionRun base p calls l f i a s xs t)
    (right : DecisionRun base p calls l f i' a' u ys v) :
    fetches xs = fetches ys := by
  rw [left.trace,right.trace]
  have before : (tailSlotState s).readReg64 (.gpr 24) = i'.flag.toBitVec := by
    rw [← flag]; exact left.regs.flag
  have after : (tailSlotState u).readReg64 (.gpr 24) = i'.flag.toBitVec := right.regs.flag
  simp only [decisionOps,choiceOps,flag,before,after]
  have place := left.pc.pc.trans right.pc.pc.symm
  cases s; cases u; dsimp only at place; cases place
  split <;> rfl

theorem SuccessExit.fetches_eq {xs ys} {first second : State}
    (baseEq : first.pc = second.pc)
    (left : SuccessExit p calls f first s xs t)
    (right : SuccessExit p calls f second u ys v) :
    fetches xs = fetches ys := by
  rw [left.trace,right.trace]
  cases first; cases second; dsimp only at baseEq; cases baseEq
  have place := left.pc.pc.trans right.pc.pc.symm
  cases s; cases u; dsimp only at place; cases place
  rfl

end Discv5.PacketEncode.ARM64
