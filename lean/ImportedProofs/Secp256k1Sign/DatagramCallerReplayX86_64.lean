import Proofs.Discv5NodeAddX86_64PeerStep
import ImportedProofs.Secp256k1Sign.DatagramHandlersX86_64

namespace Discv5.OnDatagram.X86_64
open X86 Discv5.Baseline
open SendMessage (Layout Every)
open NodeAdd.X86_64 (Access platformOrdinary accessSupported ordinary_step_write_frame)

set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

def handlerForm (x : List UInt8 × Instr) :=
  platformOrdinary x.2.op && accessSupported x.2.op

variable {l : Layout} {initial s t : Cpu} {ops : List Access} {base stop : Val}

theorem decoded_form {table : List (List UInt8 × Instr)} {i : Instr}
    (ok : table.all handlerForm = true) (bs : List UInt8)
    (found : (table.find? fun x => bs.take x.1.length == x.1).map Prod.snd = some i) :
    platformOrdinary i.op = true ∧ accessSupported i.op = true := by
  obtain ⟨pair,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  exact Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok pair (List.mem_of_find?_eq_some hit))

section
open OnMessagePacket.X86_64

theorem message_forms : encodings.all handlerForm = true := by decide +kernel

theorem message_keep (path : Replay base stop s ops t)
    (owned : Every (Allowed l initial) ops) (p : Val) (free : ¬localByte l initial p) :
    t.mem.read p = s.mem.read p := by
  induction path with
  | done => rfl
  | @next x y i tail live inside fetched rest ih =>
    cases owned with
    | cons first more =>
      simp only [fetch] at fetched
      split at fetched
      · obtain ⟨ordinary,access⟩ := decoded_form message_forms _ fetched
        apply (ih more).trans
        apply ordinary_step_write_frame live ordinary access
        intro a size addr j hj eq
        exact free (eq.symm ▸ first.write.inside _ _ addr j hj)
      · contradiction

end

section
open OnHandshake.X86_64

theorem handshake_forms : encodings.all handlerForm = true := by decide +kernel

theorem handshake_keep (path : Replay base stop s ops t)
    (owned : Every (Allowed l initial) ops) (p : Val) (free : ¬localByte l initial p) :
    t.mem.read p = s.mem.read p := by
  induction path with
  | done => rfl
  | @next x y i tail live inside fetched rest ih =>
    cases owned with
    | cons first more =>
      simp only [fetch] at fetched
      split at fetched
      · obtain ⟨ordinary,access⟩ := decoded_form handshake_forms _ fetched
        apply (ih more).trans
        apply ordinary_step_write_frame live ordinary access
        intro a size addr j hj eq
        exact free (eq.symm ▸ first.write.inside _ _ addr j hj)
      · contradiction

end

end Discv5.OnDatagram.X86_64
