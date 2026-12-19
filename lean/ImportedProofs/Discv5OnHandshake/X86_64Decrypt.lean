import ImportedProofs.Discv5OnHandshake.X86_64Tag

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


variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}
  {a : Arm64.Memory}

theorem complete_decrypt (env : Boundary c i)
    (x : Progress c i (.child .openMessage :: (.native (plan l initial).opened ::
      match (attempt i k).2 with | some _ => (plan l initial).install j src | none => (plan l initial).exit)) s)
    (call : AtChild initial.rip l q .openMessage s)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (signed : Signed l d i j c.offset src (byteView s.mem))
    (key : DeriveKeys.reference (derivation i j) = some k)
    (material : KeyBytes l i k a) (setup : Intact l a (byteView s.mem))
    (cipher : Encrypted l i c.offset k (byteView s.mem)) :
    Done c i (.child .openMessage :: (.native (plan l initial).opened ::
      match (attempt i k).2 with | some _ => (plan l initial).install j src | none => (plan l initial).exit)) s (Result c i) := by
  have uses : UsesKey i k := ⟨j,signed.found,key⟩
  obtain ⟨t,value,seg,back,fixed,frame,actual,answer⟩ :=
    run_decrypt env x.visit call work uses cipher
  have y := Progress.advance (more := (.native (plan l initial).opened ::
      match (attempt i k).2 with | some _ => (plan l initial).install j src | none => (plan l initial).exit))
    x seg (open_areas frame env.valid).2.2 fixed
  have pc := back.position (env.host.platform.image t y.visit)
  have done := complete_tag (s := s) env y pc work slot flag prior signed key material setup frame actual answer
  exact Block.prepend seg done

end Discv5.OnHandshake.X86_64
