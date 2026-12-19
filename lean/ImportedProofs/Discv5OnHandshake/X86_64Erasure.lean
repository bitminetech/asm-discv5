import ImportedProofs.Discv5OnHandshake.X86_64Progress

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

theorem raw_step (op s e t) (h : Audit c i op s e t) : Step c i op s e t := by
  cases h with
  | native path => exact .native path rfl
  | probe _ _ _ _ path _ _ => exact .probe path
  | decode x _ _ _ _ start path _ => exact .decode x start path
  | equal _ _ _ path _ => exact .equal path
  | node _ _ _ _ path _ _ => exact .node path
  | verify x _ _ _ _ _ _ _ _ start path _ _ => exact .verify x start path
  | sender _ _ _ path => exact .sender path.run
  | recipient _ _ _ path => exact .recipient path.run
  | derive _ _ _ _ _ path =>
    obtain ⟨x,entry,_,run⟩ := path.model
    exact .derive x entry run
  | decrypt _ _ _ _ path ret _ _ => exact .decrypt path ret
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

end Discv5.OnHandshake.X86_64
