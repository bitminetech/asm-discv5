import ImportedProofs.Secp256k1Sign.WhoAuthenticateARM64
import ImportedProofs.Secp256k1Sign.WhoQuiet
import ImportedProofs.Secp256k1Sign.WhoSampledARM64

namespace Discv5.OnWhoareyou.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64
set_option maxRecDepth 42000
set_option maxHeartbeats 2400000
variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout} {d : Party}

theorem PartyCall.actions {tr} (h : PartyCall l s i j d u)
    (valid : i.layout.Valid i.send) (a : Loan i j)
    (entry : Entry u) (run : Completed u v tr) :
    PacketEncode.SameBytes u.mem v.mem i.layout.actions := by
  have copied := copy_effect entry run h.len
  rw [h.dst,h.src,← Party.width i d] at copied
  exact Copied.actions (m := u.mem) (n := v.mem) copied valid
    (Party.room a d).1 (fun _ _ _ _ eq => eq)

end Discv5.OnWhoareyou.ARM64

namespace Discv5.OnWhoareyou.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.DeriveKeys.ARM64 (buffers stack Completed)
open Discv5.SendMessage (Within)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

theorem DeriveCall.actions (h : DeriveCall l s i j u) (a : Loan i j)
    (r : Completed u v) (valid : i.layout.Valid i.send) (sub : Within (DeriveKeys.ARM64.stack u) i.layout.stack) :
    PacketEncode.SameBytes u.mem v.mem i.layout.actions := by
  have out := r.outcome
  rw [h.ptr] at out
  exact derive_actions valid sub a out

end Discv5.OnWhoareyou.ARM64

namespace Discv5.OnWhoareyou.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Discv5.SendMessage (Within Changes)
open Discv5.IDSign.ARM64 (callScope)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
variable {s u v : State} {i : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

theorem SigningCall.actions {layout} {scope : BorrowScope} (h : SigningCall l s i j pt u)
    (valid : i.layout.Valid i.send) (sub : Within (IDSign.ARM64.stack u) i.layout.stack)
    (seen : ∀ q, i.layout.actions.Contains q → scope.protected q)
    (frame : ∀ q, scope.protected q → ¬(callScope layout u).exclusive q → v.mem.cells q = u.mem.cells q) :
    PacketEncode.SameBytes u.mem v.mem i.layout.actions := by
  have output : IDSign.ARM64.output u = signatureArea i := by
    rw [IDSign.ARM64.output,h.args.output]
    rfl
  refine ⟨valid.actions.1,?_⟩
  intro p hp
  have away := outside_actions valid sub hp
  have off := signature_outside valid hp
  exact read8_of_cell p (frame p (seen p hp) (fun hit => hit.elim away (fun x => off (output ▸ x))))

end Discv5.OnWhoareyou.ARM64
