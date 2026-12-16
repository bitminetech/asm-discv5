import ImportedProofs.Discv5SendMessage.SendScope
import ImportedProofs.Discv5SendMessage.Rights
import ImportedProofs.Discv5SendMessage.Accounting

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)

variable {l : Layout} {i : Input} {code read write exec : Address → Prop}

/-- Regions used at the local call boundaries. The queue payload is
    borrowed only after the encoder has produced a checked descriptor. -/
inductive Loan (l : Layout) (i : Input) : Region → Prop where
  | stack : Loan l i l.frame.stack
  | seed : Loan l i l.seed
  | cursor : Loan l i l.cursor
  | draw (d : DrawSite) : Loan l i (d.region l)
  | source : Loan l i l.sourceId
  | copied : Loan l i l.outgoingId
  | count : Loan l i (noncePrefix l)
  | context : Loan l i (contextWord l)
  | sessions : Loan l i l.sessionArea
  | destination : Loan l i l.target
  | endpoint : Loan l i l.endpoint
  | actions : Loan l i l.actions
  | actionHeader {m} (ok : PacketReady m l i) : Loan l i (actionWord l)
  | length {m} (ok : PacketReady m l i) : Loan l i (lengthWord l)
  | packet {m} (ok : PacketReady m l i) : Loan l i (payload l i)

theorem Loan.bound {region} (v : l.Valid i) (loan : Loan l i region) :
    region.Valid ∧ ∀ a, region.Contains a → privateArea l a := by
  have state {r} (h : Within r l.stateArea) :
      r.Valid ∧ ∀ a, r.Contains a → privateArea l a :=
    ⟨h.1,fun a ha => .inr (.inl (h.2 a ha))⟩
  have scratch {r} (h : Within r l.scratch) :
      r.Valid ∧ ∀ a, r.Contains a → privateArea l a :=
    ⟨h.1,fun a ha => .inr (.inr (.inl (h.2 a ha)))⟩
  cases loan with
  | stack => exact ⟨(Layout.frame_stack v).1,fun a ha => .inl ((Layout.frame_stack v).2 a ha)⟩
  | seed => exact state (Layout.seed_regions v).1
  | cursor => exact state (Layout.cursor_inside v)
  | draw d => exact scratch (draw_area v d)
  | source => exact state (source_area v)
  | copied => exact scratch (copied_area v)
  | count => exact scratch (count_area v)
  | context => exact scratch (lookup_areas v).2.2.1
  | sessions => exact state (Layout.session_inside v)
  | destination => exact ⟨(Layout.target_read v).well.1,private_read (Layout.target_read v)⟩
  | endpoint => exact ⟨(Layout.endpoint_read v).well.1,private_read (Layout.endpoint_read v)⟩
  | actions => exact ⟨v.actions.1,fun _ h => .inr (.inr (.inr h))⟩
  | actionHeader ok => exact scratch (send_bounds v ok).2.1
  | length ok => exact scratch (send_bounds v ok).2.2.2.1
  | packet ok => exact scratch (send_bounds v ok).2.2.2.2

def Grants (l : Layout) (i : Input) (read write : Address → Prop) :=
  ∀ r, Loan l i r → r.Valid ∧ ∀ a, r.Contains a → read a ∧ write a

theorem grants (v : l.Valid i) (rights : Rights l code read write exec) :
    Grants l i read write := by
  intro r loan
  obtain ⟨valid,inside⟩ := loan.bound v
  exact ⟨valid,fun a ha => rights.data a (inside a ha)⟩

theorem isolated (v : l.Valid i) (peer : Compatible l code read write) :
    Grants l i (fun a => ¬ read a) (fun a => ¬ write a) := by
  intro r loan
  obtain ⟨valid,inside⟩ := loan.bound v
  exact ⟨valid,fun a ha => peer.exclusive a (inside a ha)⟩

end Discv5.SendMessage
