import ImportedProofs.Discv5OnFindNode.RISCV64Pass

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}

open Discv5.Bucket.RISCV64 (Stable OrdinaryWordWrite)

structure FindHost (text : Address → Prop) (base : Address) (c : Driver p l code R I) (initial : Machine) (flag : Word) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link initial)
  callerLoaded : ImageMapped (view p initial) base linkedBytes
  profile : ∀ t, Discv5.Bucket.RISCV64.Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Discv5.Bucket.RISCV64.Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Discv5.Bucket.RISCV64.Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  image : ∀ a, (callerCode base).Contains a → text a
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
    Ready p t base (link initial)
  guard : ∀ op s, Reached base c initial flag op s → (∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial))
  exit : ∀ n r i s, Reached base c initial flag (.localOps .finish) s →
    Inv p base l code initial flag (.leave n r i) s →
    ExitPlatform p initial (result base (num n) s) base
  inspect : ∀ n r i k rec ok s, Reached base c initial flag (.read (r.start+k) rec ok) s →
    Inv p base l code initial flag (.scan n r i k) s → Choice r k rec ok →
    ReadGrant p base l code initial r k rec s
  mapping : ∀ n r i s, Reached base c initial flag (.emit n (packet r)) s →
    Inv p base l code initial flag (.send n r i) s → feed I R n = prepare i (packet r) →
    ∃ v : l.Valid (feed I R n), NodesSend.RISCV64.PackHost (childPC base .send) v (packet r) (c n) (emitCall base l r s)
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

end Discv5.NodesPack.RISCV64
