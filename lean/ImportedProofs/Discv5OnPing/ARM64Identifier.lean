import ImportedProofs.Discv5OnPing.ARM64Writer

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open Discv5.PacketEncode.ARM64 (fixedRegs)

variable (o : Start l i r code initial) (back : Back l initial 14 s)
    (frame : CallFrame l code (pushed initial 6).mem s.mem)
include o back frame

theorem prepare_id (mapping : ReqidOut.ARM64.TalkMapping (identifierCall initial.pc s) code)
    (platform : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true) :
    Replay initial.pc (continuation initial) s (identifierEvents initial.pc) (identifierCall initial.pc s) ∧
    Args l r (identifierCall initial.pc s) ∧ ReqidOut.ARM64.Entry (identifierCall initial.pc s) ∧
    CallFrame l code (pushed initial 6).mem (identifierCall initial.pc s).mem := by
  have same : CallFrame l code (pushed initial 6).mem (identifierCall initial.pc s).mem := frame
  have parsed := parsed_kept o.space o.save same o.parsed
  have args : Args l r (identifierCall initial.pc s) :=
    ⟨o.arch,back.sp,back.work,parsed⟩
  have cur : Cursor initial 14 s := ⟨back.pc,back.live,
    o.loaded (s := s) (frame.image o.space o.save) platform⟩
  have path := identifier_call o.entry cur
  exact ⟨path,args,finish_entry args o.space mapping back.live,same⟩

end Discv5.OnPing.ARM64
