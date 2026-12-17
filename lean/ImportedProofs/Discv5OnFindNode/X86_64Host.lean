import ImportedProofs.Discv5OnFindNode.X86_64Pass

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

structure FindHost (text : Address → Prop) (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) (initial : Cpu) (flag : Word) : Prop where
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  canonicalSite : ∀ k, canonical (sitePC initial.rip k) = true
  image : ∀ a, (callerCode initial).Contains a → text a
  child : ∀ k, canonical (childPC initial.rip k) = true
  back : canonical (continuation initial) = true
  inspect : ∀ n r i k rec ok s, Reached c initial flag (.read (r.start+k) rec ok) s →
    Inv l code initial flag (.scan n r i k) s → Choice r k rec ok →
    ReadGrant auth l code initial r k rec s
  mapping : ∀ n r i s, Reached c initial flag (.emit n (packet r)) s →
    Inv l code initial flag (.send n r i) s → feed I R n = prepare i (packet r) →
    ∃ v : l.Valid (feed I R n), NodesSend.X86_64.PackHost auth v (packet r) (c n) (emitCall initial.rip s)
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

end Discv5.NodesPack.X86_64
