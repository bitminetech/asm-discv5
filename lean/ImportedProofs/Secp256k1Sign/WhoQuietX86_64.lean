import ImportedProofs.Secp256k1Sign.WhoAuthenticateX86_64
import ImportedProofs.Secp256k1Sign.WhoQuiet
import ImportedProofs.Secp256k1Sign.WhoSampledX86_64

namespace Discv5.OnWhoareyou.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64
set_option maxRecDepth 42000
set_option maxHeartbeats 2400000
variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {d : Party}

theorem PartyCall.actions {g tr} (h : PartyCall l s i j d u)
    (valid : i.layout.Valid i.send) (a : Loan i j)
    (entry : Entry g u) (run : Completed u v tr) :
    PacketEncode.SameBytes (byteView u.mem) (byteView v.mem) i.layout.actions := by
  have copied := copy_effect entry run (n := 32) (by rw [h.len]; rfl)
  rw [h.dst,h.src,← Party.width i d] at copied
  exact Copied.actions (m := (byteView u.mem)) (n := (byteView v.mem)) copied valid
    (Party.room a d).1 (fun _ _ _ _ eq => eq)

end Discv5.OnWhoareyou.X86_64

namespace Discv5.OnWhoareyou.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.DeriveKeys.X86_64 (buffers stack Completed)
open Discv5.SendMessage (Within)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

theorem DeriveCall.actions (h : DeriveCall l s i j u) (a : Loan i j)
    (r : Completed u v) (valid : i.layout.Valid i.send) (sub : Within (DeriveKeys.X86_64.stack u) i.layout.stack) :
    PacketEncode.SameBytes (byteView u.mem) (byteView v.mem) i.layout.actions := by
  have out := r.outcome
  rw [h.ptr] at out
  exact derive_actions valid sub a out

end Discv5.OnWhoareyou.X86_64

namespace Discv5.OnWhoareyou.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.SendMessage (Within Changes)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

theorem SigningCall.actions {scope} (h : SigningCall l s i j pt u)
    (r : IDSign.X86_64.Post scope u v)
    (valid : i.layout.Valid i.send) (sub : Within (IDSign.X86_64.stack u) i.layout.stack)
    (seen : ∀ q, i.layout.actions.Contains q → scope.protected q) :
    PacketEncode.SameBytes (byteView u.mem) (byteView v.mem) i.layout.actions := by
  have output : IDSign.X86_64.output u = signatureArea i := by
    rw [IDSign.X86_64.output,h.args.output]
    rfl
  refine ⟨valid.actions.1,?_⟩
  intro p hp
  have away := outside_actions valid sub hp
  have off := signature_outside valid hp
  rw [byteView_read,byteView_read]
  exact r.frame p (seen p hp) away (fun x => off (output ▸ x))

end Discv5.OnWhoareyou.X86_64
