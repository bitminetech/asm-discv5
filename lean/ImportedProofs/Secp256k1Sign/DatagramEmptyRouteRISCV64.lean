import ImportedProofs.Secp256k1Sign.DatagramEmptyFrozenRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

variable {m n o z v : RegisterMachine} {s t u : CPU} {xs ys : List Copy.RISCV64.Access}

open Discv5.Copy.RISCV64 (Call Entry)
open Discv5.RecordChange.RISCV64 (projection)

theorem leave (h : Running runtime m s) (sp : u.reg 2 = frameSP runtime.initial)
    (mem : u.mem = s.mem) : SafeOperands u .exit := by
  have ok : ∀ r ∈ savedRegs, let q := frameSP runtime.initial + BitVec.ofNat 64 (r.2*8)
      q.toNat+8 ≤ total ∧ (Access.read q .double).permitted runtime.initial.mem = true := by
    decide +kernel
  intro a ha
  obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp (show a ∈
    savedRegs.map (fun (_,i) => Access.read (u.reg 2 + BitVec.ofNat 64 (i*8)) .double) from ha)
  rw [mem,sp]
  exact read_word h _ (span (ok _ hi).1) (ok _ hi).2

theorem rights (f : FrontRun runtime placement buffers input m n o z v t u xs ys)
    (a : Landing decoder runtime.link runtime.initial.pc (frameSP runtime.initial) buffers input
      (toDecoder runtime.link runtime.initial.pc u) v) : RouteAccess runtime place u v a plan := by
  have next := continuation a f.here (mounted f)
  refine ⟨next,protected_text,frame,by decide +kernel,?_,mapped,?_,?_⟩
  · exact fun _ _ _ _ _ impossible => (impossible empty).elim
  · intro ops es k w run drop
    have p := next.route run
    exact leave (p.running f.here protected_text) p.selected.stack (p.dropped drop).2
  · intro ops es k w run _ msg tick l out arr
    cases empty.symm.trans arr.selected

def ticket : Ticket runtime placement decoder place buffers input where
  admission := admission
  valid := valid
  space := space
  scratch := rfl
  event := rfl
  initial := encoded
  apart _ src := away (source_low src).1
  endpoint := endpoint
  payload := payload
  ready _ _ h := ready h
  ram := rfl
  endpointText := endpoint_text
  payloadText := payload_text
  middle _ _ _ a first := middle a first rfl
  grant _ _ _ a first _ h := grant a first rfl h
  decode _ _ _ _ _ _ _ a second := decode a second
  off := header
  state := pointer
  link := by decide +kernel
  load _ _ _ _ _ _ _ _ _ f := by
    have a := mounted f
    dsimp only
    rw [a.borrow]
    exact ⟨a.loader f.here,a.deployment f.here,a.loads f.here⟩
  plan := plan
  route _ _ _ _ _ _ _ _ _ f a := rights f a

end Discv5.OnDatagram.RISCV64.Example
