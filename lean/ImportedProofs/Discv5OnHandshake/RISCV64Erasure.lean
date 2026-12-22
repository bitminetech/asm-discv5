import ImportedProofs.Discv5OnHandshake.RISCV64Progress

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

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

open DeriveKeys.RISCV64 (inputs buffers)
open private projected from ImportedProofs.Discv5OnHandshake.RISCV64KeyPair

theorem raw_step (op s e t) (h : Audit c i op s e t) : Step c i op s e t := by
  cases h with
  | native path _ => exact .native path rfl
  | probe _ _ _ _ path _ _ => exact .probe path
  | decode x call _ start entry _ _ _ path _ physical _ =>
    have actual := decode_return (c := c) x call start entry path physical
    exact .decode actual.1 actual.2
  | equal _ _ _ path _ => exact .equal path
  | node _ _ _ _ path _ _ => exact .node path
  | verify x _ _ _ _ _ _ _ _ start mapping path _ _ => exact .verify x start mapping path
  | sender _ _ _ path => exact .sender path.run
  | recipient _ _ _ path => exact .recipient path.run
  | derive call work state slot _ data path =>
    obtain ⟨x,entry,input,run,report⟩ := path.model
    obtain ⟨_,_,_,args⟩ := projected (c := x) entry call work state slot
    exact .derive x entry (by rw [input,args,data]) run report
  | decrypt _ _ selected _ _ path _ _ => exact .decrypt selected path
  | put _ _ _ _ path _ => exact .put path
  | add _ _ _ _ path _ => exact .add path
  | dispatch _ _ selected _ _ path _ _ _ => exact .dispatch selected path

theorem local_trace {ops es} (path : Chain (Audit c i) ops s es t) :
    es.flatMap Event.localOps = ops.flatMap Part.localOps := by
  induction path with
  | nil => rfl
  | cons one _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih]
    cases one <;> rfl

theorem audit_execution {ops es} (path : Chain (Audit c i) ops s es t) :
    Chain (Step c i) ops s es t := by
  induction path with
  | nil => exact .nil _
  | cons one _ ih => exact .cons (raw_step _ _ _ _ one) ih

end Discv5.OnHandshake.RISCV64
