import Proofs.Discv5ShellReceiveMacOSX86WalkDatagram

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000


namespace Timer

variable {due origin : Nat} {reg : Registration origin due} {poll : PairPollResult due origin}
    {result : SelectCompletion due origin} {owners : Val → Option Nat}

variable {c : ClockReply} {q : Queue} {req : ReceiveRequest}

theorem StartRun.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val}
    {c : ClockReply} {old : CancelState} {abi : AcquireABI} {r : QueueOutput} {tr : Trace}
    {u v : Cpu}
    (h : StartRun s exports p api c old abi r tr u v) :
    Journey s exports api c tr v := by
  obtain ⟨x,front,now,dispatch,body⟩ := h
  exact ⟨x,u,front,now,dispatch,body.walk⟩

theorem AllocationFailure.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val}
    {c : ClockReply} {old : CancelState} {abi : FailureABI} {r : QueueOutput} {tr : Trace} {t : Cpu}
    (h : AllocationFailure s exports p api c old abi r tr t) :
    Journey s exports api c tr t := by
  obtain ⟨_,_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem InstalledRun.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val}
    {c : ClockReply} {old : CancelState} {abi : SetupABI} {r : QueueOutput} {tr : Trace} {v : Cpu}
    (h : InstalledRun s exports p api c old abi r tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,_,_,_,eq,a,b,d⟩ := h
  rw [List.append_assoc] at eq
  exact a.journey.append eq (b.walk.append d.walk)

theorem SetupRun.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val}
    {c : ClockReply} {old : CancelState} {abi : SetupABI} {r : QueueOutput} {tr : Trace} {v : Cpu}
    (h : SetupRun s exports p api c old abi r tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem RegistrationRun.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val} {c : ClockReply}
    {old : CancelState} {abi : TimerABI} {r : QueueOutput} {q : Queue}
    {response : RegisterOutput reg} {tr : Trace} {u v : Cpu}
    (h : RegistrationRun s exports p api c old abi r q response tr u v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,_,eq,a,b,d⟩ := h
  rw [List.append_assoc] at eq
  exact a.journey.append eq (b.walk.append d.walk)

theorem RegisterFailure.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val} {c : ClockReply}
    {old : CancelState} {abi : RegisterABI} {r : QueueOutput} {q : Queue}
    {response : RegisterOutput reg} {tr : Trace} {v : Cpu}
    (h : RegisterFailure s exports p api c old abi r q response tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem AtPair.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val} {c : ClockReply}
    {old : CancelState} {abi : TimerABI} {r : QueueOutput} {q : Queue} {result : RegisterOutput reg}
    {tr : Trace} {v : Cpu}
    (h : AtPair s exports p api c old abi r q result tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,_,_,_,eq,a,b,d⟩ := h
  rw [List.append_assoc] at eq
  exact a.journey.append eq (b.1.walk.append d.walk)

theorem ThroughPoll.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val} {c : ClockReply}
    {old : CancelState} {abi : PollABI} {r : QueueOutput} {q : Queue} {result : RegisterOutput reg}
    {out : PairOutput poll} {tr : Trace} {v : Cpu}
    (h : ThroughPoll s exports p api c old abi r q result out tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem IdleRun.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val} {c : ClockReply}
    {old : CancelState} {abi : ExitABI} {r : QueueOutput} {q : Queue} {result : RegisterOutput reg}
    {out : PairOutput poll} {tr : Trace} {v : Cpu}
    (h : IdleRun s exports p api c old abi r q result out tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem PairReceiving.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val} {c : ClockReply}
    {old : CancelState} {abi : ExitABI} {r : QueueOutput} {q : Queue} {result : RegisterOutput reg}
    {out : PairOutput poll} {tr : Trace} {v : Cpu}
    (h : PairReceiving s exports p api c old abi r q result out tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem PairDatagram.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val} {c : ClockReply}
    {old : CancelState} {abi : ExitABI} {r : QueueOutput} {q : Queue} {result : RegisterOutput reg}
    {out : PairOutput poll} {receive : NativeVolatile} {reply : NativeReceive req} {tr : Trace} {v : Cpu}
    (h : PairDatagram s exports p api c old abi r q result out receive reply tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem PairSuspended.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val} {c : ClockReply}
    {old : CancelState} {abi : ExitABI} {r : QueueOutput} {q : Queue} {result : RegisterOutput reg}
    {out : PairOutput poll} {req : ReceiveRequest} {tr : Trace} {v : Cpu}
    (h : PairSuspended s exports p api c old abi r q result out req tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem RetryRun.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val}
    {r : Fallback c due q} {tr : Trace} {v : Cpu}
    (h : RetryRun s exports p api r tr v) :
    Journey s exports api c tr v := by
  exact ThroughPoll.journey h

theorem NoBuffer.journey {s : Cpu} {exports : String → Val} {p : ProcessView} {api : Val}
    {r : Fallback c due q} {err : UInt32} {tr : Trace} {v : Cpu}
    (h : NoBuffer s exports p api r err tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem AtSelect.journey {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {r : Fallback c due q} {p : Val} {enable : NativeVolatile} {tr : Trace} {v : Cpu}
    (h : AtSelect s exports process api r p enable tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d⟩ := h
  rw [List.append_assoc] at eq
  exact a.journey.append eq (b.walk.append d.walk)

theorem ThroughSelect.journey {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {r : Fallback c due q} {p : Val} {abi : SelectABI} {out : SelectOutput result} {tr : Trace} {v : Cpu}
    (h : ThroughSelect s exports process api r p abi out tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem SelectedIdle.journey {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {r : Fallback c due q} {a : Allocation s process q owners} {out : SelectOutput result}
    {tr : Trace} {v : Cpu}
    (h : SelectedIdle s exports process api r a out tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem SelectedReceiving.journey {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {r : Fallback c due q} {a : Allocation s process q owners} {out : SelectOutput result}
    {tr : Trace} {v : Cpu}
    (h : SelectedReceiving s exports process api r a out tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem SelectedDatagram.journey {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {r : Fallback c due q} {a : Allocation s process q owners} {out : SelectOutput result}
    {receive : NativeVolatile} {reply : NativeReceive req} {tr : Trace} {v : Cpu}
    (h : SelectedDatagram s exports process api r a out receive reply tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

theorem SelectedSuspended.journey {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {r : Fallback c due q} {a : Allocation s process q owners} {out : SelectOutput result}
    {req : ReceiveRequest} {tr : Trace} {v : Cpu}
    (h : SelectedSuspended s exports process api r a out req tr v) :
    Journey s exports api c tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  exact a.journey.append eq b.walk

end Timer

end Discv5.ShellReceive.MacOS.X86_64
