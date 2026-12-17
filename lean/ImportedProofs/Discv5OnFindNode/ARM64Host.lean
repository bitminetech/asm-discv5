import ImportedProofs.Discv5OnFindNode.ARM64Pass

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

structure FindHost (text : Address → Prop) (c : Driver l code R I) (initial : State) (flag : Word) : Prop where
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ a, (callerCode initial).Contains a → text a
  guard : ∀ op s, Reached c initial flag op s → (∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
  exit : ∀ n r i s, Reached c initial flag (.localOps .finish) s →
    Inv l code initial flag (.leave n r i) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  inspect : ∀ n r i k rec ok s, Reached c initial flag (.read (r.start+k) rec ok) s →
    Inv l code initial flag (.scan n r i k) s → Choice r k rec ok →
    ReadGrant l code initial r k rec s
  mapping : ∀ n r i s, Reached c initial flag (.emit n (packet r)) s →
    Inv l code initial flag (.send n r i) s → feed I R n = prepare i (packet r) →
    ∃ v : l.Valid (feed I R n), NodesSend.ARM64.PackHost v (packet r) (c n) (emitCall initial.pc s)
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

end Discv5.NodesPack.ARM64
