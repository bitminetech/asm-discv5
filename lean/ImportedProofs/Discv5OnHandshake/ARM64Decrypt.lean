import ImportedProofs.Discv5OnHandshake.ARM64Tag

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}


variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}
  {a : Arm64.Memory}

theorem complete_decrypt (env : Boundary c i)
    (x : Progress c i (.child .openMessage :: (.native (plan l initial).opened ::
      match (attempt i k).2 with | some _ => (plan l initial).install j src | none => (plan l initial).exit)) s)
    (call : AtChild initial.pc l q .openMessage s)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i initial.mem s.mem)
    (signed : Signed l d i j c.offset src s.mem)
    (key : DeriveKeys.reference (derivation i j) = some k)
    (material : KeyBytes l i k a) (setup : Intact l a s.mem)
    (cipher : Encrypted l i c.offset k s.mem) :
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

end Discv5.OnHandshake.ARM64
