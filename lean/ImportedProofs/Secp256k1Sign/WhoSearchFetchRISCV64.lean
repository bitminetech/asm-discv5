import ImportedProofs.Secp256k1Sign.WhoJourneyScopeRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z y : RegisterMachine} {s t : CPU} {i : Input} {j : Nat} {idx : Fin 32}
    {xs : List RequestFind.RISCV64.Access} {pt : Vector UInt8 33} {keys : SessionKeys}
    {sig : ByteArray} {code : Addr → Prop}

inductive Visit (r : Runtime layout ordinary) : Block → List Access → Prop where
  | segment {tick b m n s} (run : r.localRun tick m s b n) :
      Visit r b.part (wrapperObservations s (block r.link b.part))
  | call {tick e m n} (run : r.callRun tick m e n) :
      Visit r (.call e) (fetches r.link e r.initial.pc)

def Fetches (r : Runtime layout ordinary) (bs : List Block) (es : List (List Access)) :=
  List.Forall₂ (Visit r) bs es

theorem Fetches.append {a b x y} (ha : Fetches r a x) (hb : Fetches r b y) :
    Fetches r (a ++ b) (x ++ y) := by
  induction ha with
  | nil => exact hb
  | cons first _ ih => exact .cons first ih

theorem Fetches.single {tick b} (run : r.localRun tick m s b n) :
    Fetches r [b.part] [wrapperObservations s (block r.link b.part)] :=
  .cons (.segment run) .nil

theorem Fetches.pair {tick b e start} (run : r.localRun tick m s b n)
    (call : r.callRun start n e z) (args : b.part = .args e) :
    Fetches r (OnWhoareyou.invoke e) (invokeEvents r e s) := by
  have first := Visit.segment run
  rw [args] at first
  exact .cons first (.cons (.call call) .nil)

theorem Invoked.fetches {tick b e} (h : Invoked r tick b e s m n) :
    Fetches r (OnWhoareyou.invoke e) (invokeEvents r e s) := by
  obtain ⟨_,args,call⟩ := h.path
  exact .pair args call h.args

def lookupBlocks (i : Input) :=
  searchBlocks ++ (if (find i).isSome then [.test .pending] else [])

theorem Routed.fetches (h : Routed r p i m n z xs) :
    Fetches r (lookupBlocks i) (prefixEvents r.link i r.initial (returned r n)) := by
  obtain ⟨_,args,call⟩ := h.entered.2
  obtain ⟨_,step,test⟩ := h.tested
  rw [prefixEvents,lookupBlocks]
  refine Fetches.append ((Fetches.pair args call rfl).append (.single step)) ?_
  split at test
  next hit => rw [if_pos hit,if_pos hit]; exact .single test
  next miss => rw [if_neg miss,if_neg miss]; exact .nil

theorem Ignored.fetches (h : Ignored r p i m n z y xs) :
    Fetches r (lookupBlocks i ++ [.exit]) (idleEvents r i n) :=
  h.before.fetches.append (.single h.steps)

theorem AtRandom.fetches (h : AtRandom r p i j m n z y xs) :
    Fetches r (matched ++ OnWhoareyou.invoke .drawKey) (drawEvents r i n) := by
  obtain ⟨_,args,call⟩ := h.path
  have start := h.before.fetches
  rw [lookupBlocks,(waiting_iff.mp h.wait).1] at start
  exact start.append (.pair args call rfl)

theorem KeyRun.fetches {a link tr out last} (h : KeyRun r p a link i j tr out last) :
    Fetches r drawBlocks tr.localEvents := by
  cases h with
  | done ready port ran checked =>
    obtain ⟨_,args,call⟩ := ready.path
    exact (ready.before.fetches.append (.pair args call rfl)).append (.single checked.tested)

end Discv5.OnWhoareyou.RISCV64
