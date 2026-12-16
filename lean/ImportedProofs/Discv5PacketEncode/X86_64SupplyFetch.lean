import ImportedProofs.Discv5PacketEncode.X86_64HeaderFetch

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


variable {i' : Input} {a' : Authdata} {t u v : Cpu}

theorem SupplyBlock.fetches_eq {j e d}
    (left : SupplyBlock base p calls g l f i a j s e t)
    (right : SupplyBlock base p calls g l f i' a' j u d v) :
    fetches e.localOps = fetches d.localOps := by
  rw [left.ops,right.ops]
  have place := left.pc.pc.trans right.pc.pc.symm
  cases j <;>
    simp only [supplyOps,fetches,List.map_append,aadListTrace,plainListTrace,maskListTrace,
      toMaskTrace,wireListTrace,fieldSetupTrace,fromMaskTrace,sealedTrace,
      wireIVTrace,List.map_cons,List.map_nil]
  · simp only [toMaskArgs,toMask2,toMask1,maskListState,maskList2,maskList1,
      plainListState,plainList4,plainList3,plainList2,plainList1,
      aadListState,aadList3,aadList2,aadList1,putWord,place]
  · simp only [setupField,wireIVArgs,wireIV2,wireIV1,wireListState,
      wireList2,wireList1,putWord,place]
  · simp only [fromMaskState,fromMask3,fromMask2,fromMask1,place]
  · simp only [sealedState,sealed2,sealed1,place]

theorem DecisionRun.fetches_eq {xs ys}
    (flag : i.flag = i'.flag)
    (left : DecisionRun base p calls g l f i a s xs t)
    (right : DecisionRun base p calls g l f i' a' u ys v) :
    fetches xs = fetches ys := by
  rw [left.trace,right.trace]
  have before : (tailSlotState base s).regs.r15 = i'.flag.toBitVec := by
    rw [← flag]; exact left.regs.flag
  have after : (tailSlotState base u).regs.r15 = i'.flag.toBitVec := right.regs.flag
  simp only [decisionOps,choiceOps,flag,before,after]
  have place := left.pc.pc.trans right.pc.pc.symm
  have live := left.pc.live
  have live' := right.pc.live
  cases s; cases u; dsimp only at place live live'; cases place; cases live; cases live'
  split <;> rfl

theorem SuccessExit.fetches_eq {xs ys} {first second : Cpu}
    (baseEq : first.rip = second.rip)
    (left : SuccessExit p calls f first s xs t)
    (right : SuccessExit p calls f second u ys v) :
    fetches xs = fetches ys := by
  rw [left.trace,right.trace]
  cases first; cases second; dsimp only at baseEq; cases baseEq
  have place := left.pc.pc.trans right.pc.pc.symm
  have live := left.pc.live
  have live' := right.pc.live
  cases s; cases u; dsimp only at place live live'; cases place; cases live; cases live'
  rfl

end Discv5.PacketEncode.X86_64
